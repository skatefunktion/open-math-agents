"""Examples of simultaneous removal of prescribed denominator prime powers."""
from math import gcd

def solution(P,m,v):
    assert P>1 and m*m>3*P**12 and gcd(2*m,P)==1
    assert (v**4+2*m**6)%P**2==0
    R=P**6
    A,B=m*m-3*R**2,m*m-R**2
    n=2*A**3*B**2
    assert (A*B)**3-(A*A*B)**2==n*P**12
    assert gcd(A*B,P)==1
    q=8*A*A*(m+R)*(m*m-6*m*R-3*R*R)
    j=v**4-6*A*(m+R)*(m-3*R)*(m+3*R)**2
    assert gcd(q*j,P)==1 and (q+m*j)%P**2==0
    Y=A*B*j**2+2*A*(m+R)*q*j+(m+3*R)**2*q**2
    Z=(A**2*B*j**3+3*A*B*(m+R)*q*j**2+
       3*A*(m+R)*(m+3*R)*q**2*j+(m+3*R)**3*q**3)
    assert Y%P**4==0 and Z%P**6==0
    x,y,z=abs(v*q*j**2),Y//P**4*j**2,abs(Z//P**6*j**3)
    assert y**3-x**4-z**2==n*j**12
    return n,x,y,z,j

if __name__=="__main__":
    for P in (3,9,11,19,27,33,57,99,121,209,297):
        m=2*P**6+1
        v=next(i for i in range(1,P**2) if (i**4+2*m**6)%P**2==0)
        n,x,y,z,j=solution(P,m,v)
        print(f"P = {P:3}, v = {v:5}, gcd(P,j) = {gcd(P,j)}")
    for m in range(1264,1500):
        if m%3:
            n,x,y,z,j=solution(3,m,2)
            assert n%3==2 and (n*j**12)%3==2
    print("All displayed cases and the P=3 family through m=1499 passed.")
