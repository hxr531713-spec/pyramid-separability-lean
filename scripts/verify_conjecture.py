"""C-001, exact Pyramid certificates. No floating arithmetic, sampling or assert.
Run python scripts/verify_conjecture.py. The old DEMO-00 lives in verify_demo.py.
"""
from functools import lru_cache
import sys

try:
    import sympy as s
except ImportError:
    sys.exit(f'Install SymPy: "{sys.executable}" -m pip install sympy')

R = s.Rational
g, h, r, x, y, t = s.symbols("g h r x y t", real=True)
a = (1+g)/4
q = r**2
G = s.groebner([r**2+2*h*r-1, h**2-a, g**2-5], r, h, g, domain=s.QQ)
c = q/8
eps = (3-g)*q/4  # 5*c/(1+a)^2
I9 = s.eye(9)


def zero(name, value, basis=None):
    value = s.expand(value)
    if value.has(s.Float):
        raise ValueError(f"Float in {name}")
    if basis is not None:
        value = basis.reduce(value)[1]
    if value != 0:
        raise ArithmeticError(f"{name}: nonzero residual {value}")


def matrix_zero(name, matrix, basis=None):
    for ij, value in matrix.todok().items():
        zero(f"{name} {ij}", value, basis)


def realification():
    # Ar,Ai,Br,Bi stand for real projections of the four components onto
    # a single pair of real UPB factors. The identity holds term by term.
    ar, ai, br, bi = s.symbols("ar ai br bi", real=True)
    U, V = s.symbols("U0:2", positive=True), s.symbols("V0:2", positive=True)
    z = (ar+s.I*ai)*(br+s.I*bi)
    expr = z*s.conjugate(z)
    terms = (ar,ai), (br,bi)
    for mask in range(1,16):
        if not (mask & 3 and mask & 12):
            continue
        weights, rhs, null = 0, 0, {}
        for i in range(2):
            if not mask & (1 << i):
                null[terms[0][i]] = null[U[i]] = 0
            if not mask & (4 << i):
                null[terms[1][i]] = null[V[i]] = 0
        for i in range(2):
            for j in range(2):
                if U[i] in null or V[j] in null:
                    continue
                weights += U[i]*V[j]
                rhs += U[i]*V[j]*(terms[0][i]**2/U[i])*(terms[1][j]**2/V[j])
        zero("A1 weights", weights-((U[0]+U[1])*(V[0]+V[1])).subs(null))
        zero("A1 projections", expr.subs(null)-rhs)
    print("A1 convex weights and realification: 0 (all 9 nonempty support pairs)")


def average_matrix():
    # s72 = sqrt((5+g)/8), sin(144 degrees) = (g-1)*s72/2.
    b = s.Symbol("s72")
    d = (g-1)/4
    coords = [(1,0),(d,b),(-a,2*d*b),(-a,-2*d*b),(d,-b)]
    H = s.zeros(9)
    gram = s.groebner([b**2-(5+g)/8,g**2-5],b,g,x,y,domain=s.QQ)
    for j,(C,S) in enumerate(coords):
        for k,(D,T) in enumerate(coords):
            dot = [1,d,-a,-a,d][(j-k)%5]
            zero("A0 pentagon",C*D+S*T-dot,gram)
            dot2 = [1,d,-a,-a,d][2*(j-k)%5]
            zero("A0 product Gram",(dot+a)*(dot2+a)-(1+a)**2*int(j==k),gram)
        D,T = coords[(2*j)%5]
        e = s.kronecker_product(s.Matrix([C,S,x]),s.Matrix([D,T,y]))
        H += e*e.T/5
    H = H.applyfunc(lambda z: gram.reduce(s.expand(z))[1])
    P = ((3-g)*2*H.subs({x:h,y:h})).applyfunc(lambda z:G.reduce(s.expand(z))[1])
    zero("A0 normalization", 2*(3-g)*(1+a)**2-5,G)
    Q = I9-P
    matrix_zero("A0 projection",P*P-P,G)
    matrix_zero("A0 transpose",s.Matrix(9,9,lambda i,j:
        P[i,j]-P[3*(i//3)+j%3,3*(j//3)+i%3]),G)
    zero("A0 rank",s.trace(Q)-4,G)
    print("A0 Gram, projector, partial transpose, trace: 0")
    return H,Q


def phases(H):
    # Laurent characters L=e^(i alpha), M=e^(i beta), Z=e^(2 pi i j/5).
    L,M,Z = s.symbols("L M Z", nonzero=True)
    def cos(z):
        return (z+1/z)/2
    raw = s.expand((cos(L/Z)+h*x)**2*(cos(M/Z**2)+h*y)**2)
    mean = sum(term.subs(Z,1) for term in s.Add.make_args(raw)
               if term.as_powers_dict().get(Z,0)%5 == 0)
    base = (R(1,2)+h**2*x**2)*(R(1,2)+h**2*y**2)
    form = base+h*(x*cos(L*M**2)+y*cos(L**2/M))/2
    zero("A2 Fourier",mean-form)
    # Independent verification from the radical coordinates, not the filter.
    C,S,D,T = s.symbols("C S D T",real=True)
    e = s.kronecker_product(s.Matrix([C,S,x]),s.Matrix([D,T,y]))
    l1 = C*(D**2-T**2)-2*S*D*T
    l2 = D*(C**2-S**2)+2*T*C*S
    alg = s.groebner([C**2+S**2-1,D**2+T**2-1],C,D,S,T,x,y,h,domain=s.QQ)
    zero("A2 coordinates",(e.T*H.subs({x:h,y:h})*e)[0]-base-h*(x*l1+y*l2)/2,alg)
    for z,w in [(l1,S*(D**2-T**2)+2*C*D*T),(l2,2*C*S*D-T*(C**2-S**2))]:
        zero("A2 unit harmonic",z**2+w**2-1,alg)
    for sx in (-1,0,1):
        for sy in (-1,0,1):
            subs = {x:sx*x,y:sy*y,L:-sx if sx else 1,M:-sy if sy else 1}
            zero("A2 signed phases", mean.subs(subs)-base.subs(subs)
                 +h*(abs(sx)*x+abs(sy)*y)/2)
    print("A2 Laurent expansion, radical coordinates, signed phases: 0")
    fixed = mean.subs({L:-1,M:-1,x:-1,y:1})
    optimum = mean.subs({L:1,M:-1,x:-1,y:1})
    zero("A2 phase counterexample",fixed-optimum-h)
    print("A2 fixed pi,pi minus optimum at x=-1,y=1 (numerators): h > 0")


def sos():
    # First verification uses the original cubic only, with a formal variable A0.
    a0 = s.Symbol("a0")
    N = (R(1,2)+a0*x**2)*(R(1,2)+a0*y**2)-h*(x+y)/2
    D = (1+x**2)*(1+y**2)
    nr,dr = [z.subs({x:r,y:r}) for z in (N,D)]
    cubic = (4*a0**2-2*a0)*r**3+3*h*r**2+(2*a0-1)*r-h
    basis = s.groebner([a0**2-a0/2-R(1,4),h**2-a0,cubic],r,h,a0,x,y,domain=s.QQ)
    zero("A3 derivative",s.diff(nr,r)*(1+r**2)-4*r*nr-cubic)
    zero("A3 factor",cubic-(r+h)*(r**2+2*h*r-1),basis)
    A,B = a0/2-nr/dr,a0**2-nr/dr
    rhs = B*(x*y-r**2)**2+(A-B*r**2)*((x-r)**2+(y-r)**2)+B*r**2*(x+y-2*r)**2
    # dr > 0. No specialization to the positive root in the SOS test.
    zero("A4 SOS",s.cancel(dr*(N-(nr/dr)*D-rhs)),basis)
    print("A3 derivative and factorization: 0; A4 original SOS residual: 0")
    sub = {a0:a}
    zero("A4 value", nr.subs(sub)-c*dr,G)
    zero("A4 A",8*q*(a/2-c)-(1-2*q),G)
    zero("A4 B",8*q*(a**2-c)-1,G)
    zero("A4 second coefficient",8*q*(a/2-c-(a**2-c)*q)-(1-3*q),G)
    zero("A4 epsilon",eps*(1+a)**2-5*c,G)
    zero("A4 radical", (1-2*eps)**2-(3*g-5)/2,G)
    zero("A4 sign",1-2*eps-(3-g)*h*(h+r),G)
    # sqrt(5)>2 gives a>3/4, h>3/4. Hence r^2+2hr-1
    # is positive at 1/2 and negative at 0. Thus 0<q<1/4.
    if not (2**2 < 5 < 3**2 and R(3,4)**2 < R(3,4)
            and R(1,4)+R(3,4)-1 == 0 and 1-3*R(1,4) > 0):
        raise ArithmeticError("A4 rational sign certificates")
    print("A4 r=sqrt(1+a)-sqrt(a); q=r^2 in (0,1/4); c=q/8")
    print("A4 B=1/(8q)>0; A-Bq=(1-3q)/(8q)>0")
    print("A4 epsilon=(1-sqrt((3*sqrt(5)-5)/2))/2")


def extensions(H,Q):
    # Project the five minimizing products into the support of Q.
    matrix_zero("E1 ensemble",4*Q*H.subs({x:-r,y:-r})*Q
                -(1-eps)*(1+q)**2*Q,G)
    P = I9-Q
    rho = (1-t)*Q/4+t*I9/9
    trace_basis = s.groebner(list(p.as_expr() for p in G.polys),r,h,g,t,domain=s.QQ)
    zero("witness",s.trace((P-eps*I9)*rho)-5*t/9+eps,trace_basis)
    print("A5 witness expectation and projected five-state E1 ensemble: 0")

    # Independent extension: S = Q+t I. A real product mixture has six
    # moments (W,M_left,M_right,D,K_left,K_right with the two M's equal here).
    W = 2*(g-1)+4*t
    M = 3-g+2*t
    D = t
    K = 2*(3-g)*h
    S = Q+t*I9
    L = S[6,0]-S[7,1]-2*S[6,4]
    J = S[2,0]-S[5,3]+2*S[2,4]
    for expr in (sum(S[i,i] for i in [0,1,3,4])-W,
                 S[6,6]+S[7,7]-M,S[2,2]+S[5,5]-M,S[8,8]-D,L+K,J+K,
                 K**2-8*(g-2)):
        zero("noise moments",expr,trace_basis)
    # H is the mean of the five unnormalized product projectors. Recover
    # all 81 entries from its coefficient matrices (not just the moments).
    def coeff(i,j):
        return H.applyfunc(lambda v: v.expand().coeff(x,i).coeff(y,j))
    H0,H1,H2,H3 = coeff(0,0),coeff(1,0),coeff(0,1),coeff(2,0)
    H4,H5 = coeff(0,2),coeff(2,2)
    matrix_zero("noise basis",H-H0-x*H1-y*H2-x**2*H3-y**2*H4-x**2*y**2*H5)
    matrix_zero("noise target",S-W*H0+K*(H1+H2)-M*(H3+H4)-D*H5,trace_basis)
    # Realignment after diag(1,1,l) on each side, with l^2=s0.
    ell = s.Symbol("ell",positive=True)
    F = s.diag(1,1,ell)
    basis = [s.diag(1,1,0)/s.sqrt(2),s.diag(0,0,1),s.diag(1,-1,0)/s.sqrt(2)]
    for i,j in [(0,1),(0,2),(1,2)]:
        A = s.zeros(3)
        A[i,j] = A[j,i] = 1/s.sqrt(2)
        basis.append(A)
    T = s.kronecker_product(F,F)
    sigma = T*S*T
    corr = s.Matrix(6,6,lambda i,j:s.trace(sigma*s.kronecker_product(basis[i],basis[j])))
    blocks = s.diag(s.Matrix([[W/2,M*ell**2/s.sqrt(2)],
                               [M*ell**2/s.sqrt(2),D*ell**4]]),s.zeros(4))
    for i,j,sign in [(2,4,-1),(3,5,-1),(4,2,-1),(5,3,1)]:
        blocks[i,j] = sign*K*ell/2
    filt = s.groebner([h**2-a,g**2-5],h,g,t,ell,domain=s.QQ.algebraic_field(s.sqrt(2)))
    matrix_zero("filter coefficients",corr-blocks,filt)
    criterion = 256*K**4-144*M*W*K**2-162*D*W**3
    for p,sign in [(R(13609832,10**8),1),(R(13609833,10**8),-1)]:
        expr = trace_basis.reduce(s.expand(criterion))[1].subs(t,4*p/(9*(1-p))).expand()
        # Sign of u+v*sqrt(5) by rational comparison of squares.
        u,v = expr.subs(g,0),expr.coeff(g)
        if not (u*v < 0 and sign*u*(u**2-5*v**2)>0):
            raise ArithmeticError("filtered root isolation")
    print("Filtered criterion: coefficient matrix OK, 13609832/10^8 < p_F < 13609833/10^8")
    delta = 2*K**2-W*M
    f = t**2-(3+g)*t+(3-g)/2
    zero("noise polynomial",delta**2-W**3*D-(224-96*g)*(1+t)*f,trace_basis)
    zero("noise sign", delta-8*(g-2-t-t**2),trace_basis)
    zero("noise discriminant",M**2-W*D-(3-g)**2-(14-6*g)*t,trace_basis)
    # Check 0 < t0 < 1/10 and delta > 0 throughout via sqrt(5)>20/9.
    if not (R(20,9)**2 < 5 < 3**2 and
            f.subs({g:R(20,9),t:R(1,10)}) < 0 and
            R(20,9)-2-R(1,10)-R(1,100) > 0):
        raise ArithmeticError("noise isolation")
    E = s.Symbol("E")
    at_boundary = s.groebner([E**2-8-8*g,g**2-5],E,g,domain=s.QQ)
    zero("noise root",f.subs(t,(3+g-E)/2),at_boundary)
    # Symmetric pair of slopes: sum 2K/W and product delta/W^2.
    # Clear positive denominators before reduction.
    bound = s.groebner([f,h**2-a,g**2-5],t,h,g,domain=s.QQ)
    zero("noise second moment",4*K**2-2*delta-2*M*W,bound)
    zero("noise fourth moment",delta**2-D*W**3,bound)
    zero("noise slope sign",K**2-delta-(W*M-K**2),bound)
    zero("noise slope discriminant",W*M-K**2-8*t*(1+t),trace_basis)
    zero("noise pair normalization",W+2*M+D-4-9*t,trace_basis)
    print("Extension: noise moments, polynomial and ten-product state certificate: 0")


def threshold(H, Q):
    """Two independent lower certificates and the orbit decomposition."""
    l,m,n,o,U,V = s.symbols("l m n o U V", real=True)
    W,M,K = 2*(g-1)+4*t, 3-g+2*t, 2*(3-g)*h
    delta = 2*K**2-W*M
    f = t**2-(3+g)*t+(3-g)/2
    # Weighted Lagrange identity, valid at zero lengths and zero masses.
    weights = s.symbols("w0:4", nonnegative=True)
    for i2 in (n*m+o*l,n*o):
        pairs = [(l*m,i2),(0,n),(m,0),(n,l)]
        A,B = zip(*pairs)
        def dot(a,b):
            return sum(w*x*y for w,x,y in zip(weights,a,b))
        zero("weighted CS",dot(A,A)*dot(B,B)-dot(A,B)**2-
             sum(weights[i]*weights[j]*(A[i]*B[j]-A[j]*B[i])**2
                 for i in range(4) for j in range(i)))
    zero("mixed term",(n*m+o*l)**2-n**2*m**2-o**2*l**2-2*l*m*n*o)
    zero("scaled SOS",V*(U*l*m-n*m-o*l)**2+(V*l*m-n*o)**2-
         (V*(U**2+V)*l**2*m**2+V*(n**2*m**2+o**2*l**2)+n**2*o**2
          -2*U*V*l*m*(n*m+o*l)))
    test = V*(U**2+V)*W+2*V*M+t-4*U*V*K
    slope = 4*V*(U**2+V)+4*V+1
    zero("witness slope",test.diff(t)-slope)
    B = s.Symbol("B")
    ideal = s.groebner([B**2-W*M+K**2,f,h**2-a,g**2-5],B,t,h,g,domain=s.QQ)
    X,Y = (K+B)/W,(K-B)/W
    def check(name,expr):
        zero(name,s.cancel(expr).as_numer_denom()[0],ideal)
    for name,expr in [
        ("sum",W*(X+Y)-2*K),("product",W**2*X*Y-delta),
        ("second",W*(X**2+Y**2)-2*M),("fourth",W*X**2*Y**2-t),
        ("touch",test.subs({U:X+Y,V:X*Y})),
        ("norm",W*(1+X**2)*(1+Y**2)-4-9*t)]:
        check(name,expr)
    # H was computed from the five raw tensor products, including the zero entries.
    projections = H.subs({x:-X,y:-Y})+H.subs({x:-Y,y:-X})
    target = Q+t*I9
    for i in range(9):
        for j in range(9):
            check(f"ten terms {i},{j}",W*projections[i,j]/2-target[i,j])
    check("trace",s.trace(target)-4-9*t)
    zero("equal weights",10*R(1,10)-1)
    # Rational isolation: f is decreasing on [0,1/10]. Both bracket
    # points are mapped back through p -> t, with 9(1-p)>0.
    lo,hi = R(14272589556874,10**14),R(14272589556875,10**14)
    for p,sign in [(0,1),(lo,1),(hi,-1)]:
        z = 4*s.sympify(p)/(9*(1-p))
        val = f.subs(t,z)
        u,v = val.subs(g,0),val.coeff(g)
        if not (0 <= z < R(1,10) and u > 0 > v and sign*(u**2-5*v**2)>0):
            raise ArithmeticError("branch isolation")
    # 20/9 < g < 7/3: radicands for h and the smaller root are positive.
    # WM-K^2=8t(1+t)>0 and K^2-B^2=delta>0 imply 0<Y<X.
    if not (R(20,9)**2 < 5 < R(7,3)**2 and 3+R(20,9)>R(2,10)
            and 224-96*R(7,3)==0 and R(20,9)-2-R(11,100)>0
            and 2*(R(20,9)-1)>0 and 0<lo<hi<1):
        raise ArithmeticError("denominator or root sign")
    p,p0 = s.symbols("p p0")
    value = (1-p)*test.subs(t,0)/4+p*slope/9
    zero("affine comparison",(1-p0)*value-(1-p)*value.subs(p,p0)-(p-p0)*slope/9)
    zero("pure noise",value.subs(p,1)-slope/9)
    matrix_zero("p=1",I9/9-s.diag(*([R(1,9)]*9)))
    rho = (1-p)*Q/4+p*I9/9
    matrix_zero("convex extension",(1-p0)*rho-(1-p)*rho.subs(p,p0)-(p-p0)*I9/9)
    print("A6-A8: CS, SOS, exact signs, trace, weights, 81 entries, p=1: OK")


def complex_tests():
    def sym(A):
        return s.Matrix(9,9,lambda i,j:
            s.re(A[i,j]+A[3*(j//3)+i%3,3*(i//3)+j%3])/2)
    vectors = [s.Matrix(v) for v in [(0,0,-2),(3,-4,0),(1,0,-1),
               (0,s.I,2*s.I),(1+s.I,-3*s.I,2-s.I),(0,0,0),(10**6,1,-1)]]
    for u in vectors:
        for w in vectors:
            z = s.kronecker_product(u,w)
            out = s.zeros(9)
            for b in (s.re(u),s.im(u)):
                for c0 in (s.re(w),s.im(w)):
                    v = s.kronecker_product(b,c0)
                    A = v*v.T
                    out += A
                    l2,m2 = b[0]**2+b[1]**2,c0[0]**2+c0[1]**2
                    L,J = A[6,0]-A[7,1]-2*A[6,4],A[2,0]-A[5,3]+2*A[2,4]
                    if L**2>b[2]**2*l2*m2**2 or J**2>c0[2]**2*m2*l2**2:
                        raise ArithmeticError("phase estimate")
            matrix_zero("complex product",sym(z*z.H)-out)
    print("A6: 49 complex, real, imaginary, vertical, signed and degenerate pairs: OK")


def main():
    print("SymPy",s.__version__,"C-001 exact arithmetic")
    H,Q = average_matrix()
    realification()
    phases(H)
    sos()
    extensions(H,Q)
    threshold(H,Q)
    complex_tests()
    print("PASS: exact algebra checks (not a Lean proof)")


if __name__ == "__main__":
    main()
