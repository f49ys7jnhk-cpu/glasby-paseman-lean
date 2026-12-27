"""Unit-weight Glasby-Paseman peaks. Pure Python 3, integer arithmetic only.

Run: python scripts/verify_peaks.py
The analytic bound in Lean/Analytic.lean covers n >= cutoff(p).
We use n = r+1, so a positive sign means F(r+1)>F(r).
"""
from math import comb

B = 1 << 96

def cutoff(p):
    zden = 2**p - 1
    num, den = p*(p-1)*zden, 4*(zden - 3*p)
    return (num+den-1)//den

def normalized(m,k,p,mirror=False):
    """Enclose B times sum_{i<=k}(C(m,i)/C(m,k))**p.
    If mirror, k=floor(m/2), and we sum the full symmetric row.
    """
    if not (0 <= 2*k <= m) or (mirror and k!=m//2):
        raise ValueError("Invalid range")
    lo = hi = B
    left = right = B if not mirror or 2*k==m else 2*B
    w = 2 if mirror else 1
    for i in range(k,0,-1):
        a,b = i**p,(m-i+1)**p
        lo = (lo*a)//b
        hi = (hi*a+b-1)//b
        left += w*lo
        right += w*hi
        if hi<=1:
            right += w*(i-1)*hi
            break
    return left,right

def exact(m,n,p):
    def S(m,k):
        return sum(comb(m,i)**p for i in range(k+1))
    u,v = S(m,n)*S(n-1,n-1), S(m,n-1)*S(n,n)
    return (u>v)-(u<v)

def sign(m,n,p,prev,cur):
    # T=N_(n-1)/C(m,n-1)^p. U_j=D_j/C(j,floor(j/2))^p.
    # Compare (n^p*T+(m-n+1)^p)*ceil(n/2)^p*U_(n-1)
    # against n^(2p)*T*U_n. Cross-multiply with B exactly.
    l,h=normalized(m,n-1,p)
    a,b,c=n**p,(m-n+1)**p,((n+1)//2)**p
    if (a*h+b*B)*c*prev[1]<a*a*l*cur[0]:
        return -1
    if (a*l+b*B)*c*prev[0]>a*a*h*cur[1]:
        return 1
    return exact(m,n,p)

def certify(p):
    prev=normalized(1,0,p,True)
    exceptions=[]
    for n in range(2,cutoff(p)):
        cur=normalized(n,n//2,p,True)
        # m <= 3n-2: the numerator growth increases strictly in m.
        m=3*n-2
        s=sign(m,n,p,prev,cur)
        if n<=25 and s!=exact(m,n,p):
            raise ArithmeticError("Independent check failed")
        if s==0:
            raise ArithmeticError(("tie",p,m,n))
        if s>0:
            if sign(m-1,n,p,prev,cur)!=-1:
                raise ArithmeticError(("check next row",p,m-1,n))
            exceptions.append(m)
        prev=cur
    return exceptions

if __name__=='__main__':
    total=positive=0
    for p in range(4,101):
        ex=certify(p)
        if ex != [6*j+1 for j in range(1,len(ex)+1)]:
            raise ArithmeticError(("unexpected residue",p))
        print(f"p={p:3d}  cutoff={cutoff(p):4d}  shifted rows: {ex}",flush=True)
        total+=cutoff(p)-2
        positive+=len(ex)
    print(f"Boundary tests: {total}. Additional tests: {positive}. No ties.")
