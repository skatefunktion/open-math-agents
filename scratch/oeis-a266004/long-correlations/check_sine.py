"""Finite checks of the trigonometric formulae. Python 3 with mpmath."""
from math import isqrt
from mpmath import mp

mp.dps = 90


def angle(d):
    r = mp.sqrt(d)
    return 2*mp.pi*min(r-isqrt(d), isqrt(d)+1-r)


def kernel(h, t):
    a = mp.pi/h
    return 4*mp.fsum(mp.sin(j*a)*mp.cos(j*t) for j in range(h))/mp.sin(a)


def check_score():
    pairs = 0
    for h in range(2, 13):
        for d in range(h*h):
            t = angle(d)
            for k in (h, 2*h):
                assert abs((mp.cos(mp.pi/k)-mp.cos(t))*kernel(k,t) +
                           2*(1+mp.cos(k*t))) < mp.mpf('1e-75')
            score = kernel(h,t)+kernel(2*h,t)+mp.mpf(7)/8
            assert (score>0) == (isqrt(d)**2==d)
            f = [5, 10123, 211117]
            a = [4, -7, 5]
            amp = mp.fsum(x*y*mp.cos((i-j)*t)
                          for i,x in zip(f,a) for j,y in zip(f,a))
            assert abs(amp-abs(mp.fsum(x*mp.expj(i*t)
                                 for i,x in zip(f,a)))**2) < mp.mpf('1e-75')
            pairs += 1
    print(f"{pairs} kernel, score and separated-frequency checks")


def roots(n, h, ycap):
    for y in range(ycap+1):
        for x in range(isqrt(isqrt(y**3))+1):
            d = y**3-x**4-n
            if 0 <= d < h*h:
                yield d


def verify_filters(n,h,ycap,b):
    vals = list(roots(n,h,ycap))
    signal = [angle(d) for d in vals]
    count = sum(isqrt(d)**2==d for d in vals)
    def g(i):
        return mp.fsum(mp.cos(i*t) for t in signal)
    r = (2*len(vals)).bit_length()
    block = [g(i) for i in range(b,b+r*(2*h-1)+1)]
    for _ in range(r):
        block = [mp.fsum(block[i:i+2*h])/(2*h) for i in range(len(block)-2*h+1)]
    assert len(block)==1 and abs(block[0]-count) <= mp.mpf(len(vals))/2**r < mp.mpf('.5')
    for stable in [False,True]:
        shifts = []
        for d in range(h*h):
            if isqrt(d)**2==d:
                continue
            t = angle(d)
            j = int(mp.ceil(mp.pi/(2*t))) if stable else 1
            c = mp.cos(j*t)
            assert not stable or c <= 0
            shifts.append((j,c))
        v = [g(i) for i in range(b,b+1+2*sum(j for j,_ in shifts))]
        for j,c in shifts:
            v = [(v[i+2*j]-2*c*v[i+j]+v[i])/(2*(1-c)) for i in range(len(v)-2*j)]
        assert len(v)==1 and abs(v[0]-count)<mp.mpf('1e-40')
    print(f"n={n}, H={h}, start={b}, pairs={len(vals)}, exact={count}, mean={mp.nstr(block[0],13)}")
    return count


if __name__ == '__main__':
    check_score()
    hits = [verify_filters(n,h,y,10**15+13*n) for n,h,y in [(1,6,6),(2,6,6),(11,7,7),(50,9,8)]]
    assert 0 in hits and max(hits)>0
