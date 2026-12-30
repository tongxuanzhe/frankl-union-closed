"""Exact arithmetic and an independent row enumeration for notes 214."""
from itertools import product
from fractions import Fraction as F

def submasks(bits):
    t = bits
    while True:
        yield t
        if not t:
            break
        t = (t-1) & bits

def scan(rows):
    # Item i of columns stores bit i of all 98 counters at once.
    seen = set()
    columns = []
    for z in rows:
        assert 0 <= z < 1 << 98 and z not in seen
        seen.add(z)
        i = 0
        while z:
            if i == len(columns):
                columns.append(0)
            columns[i], z = columns[i] ^ z, columns[i] & z
            i += 1
    counts = [sum(((b >> j) & 1) << i for i,b in enumerate(columns))
              for j in range(98)]
    return len(seen), counts

def base():
    for group in [0]+[((1<<20)-1) << (18+20*r) for r in range(4)]:
        for c in range(1<<18):
            yield c|group
    yield (1<<98)-1

def test():
    var = [31 << (18+20*r) for r in range(4)]
    top = ((1<<98)-1)^((1<<18)-1)
    fixed = top ^ sum(var)
    for a in submasks(sum(var)):
        yield fixed | a | 1023
    for c in range(1024):
        yield c
        for r in range(4):
            constant = fixed & (((1<<20)-1) << (18+20*r))
            for a in submasks(var[r]):
                yield c | a | constant

def exact98():
    h,u = scan(base())
    w,v = scan(test())
    assert (h,w)==(1310721,1180672)
    total = [0]*98
    # Generate every labelled count by rotation of a full sample table.
    for c,k in product(range(18),range(4)):
        for j,x in enumerate(v):
            if j < 18:
                i = (j+c)%18
            else:
                r,l = divmod(j-18,20)
                i = 18+20*r+(l+5*k)%20
            total[i] += x
    gaps = [(u[j]-h)*(72*w)+total[j]*h for j in range(98)]
    assert gaps == [2727348817920]*18 + [154686947328]*80
    print("enumerated",h,w,"degree classes",sorted(set(zip(u,total))))
    assert 2**(40*3+20)>h**4

def labelled():
    h=6*2**32+1
    P,D=2**30,2**17*(1+5*2**6)
    w=P+D
    M=h+23*w
    C=[{(32*j//23+k)%32 for k in range(17)} for j in range(23)]
    B=[{(j+k)%23 for k in range(6)} for j in range(23)]
    assert all(len(a|b)>=7 for a in B for b in B if a!=b)
    assert len({tuple(sorted(a)) for a in B})==23
    n=[sum(i in a for a in C) for i in range(32)]
    m=[sum(i in a for a in B) for i in range(23)]
    assert min(n)==12 and set(m)=={6}
    # Degrees after taking internal complements.
    a=[(h-1)//2+23*w-j*(P+D//2) for j in n]
    b=[5*2**32+23*w-(46-j)*(P+2**23)//2 for j in m]
    c=[(23-j)*w for j in range(23)]
    gaps=[M-2*max(x) for x in (a,b,c)]
    assert gaps==[610926593,441581569,106037249]
    assert min(gaps)>0 and w<2**35
    print("tagged",M,gaps)
    h=4*2**70+1
    P,D=2**69,2**40*(1+3*2**23)
    w=P+D
    assert 20*D<P and 7*w<h
    assert 4*P*2>7*w and 13*P*4>14*w*3
    assert 2*((h-1)//2+7*w-4*P)<h+7*w
    assert 2*(3*2**70+7*w-13*P//2)<h+7*w
    print("three large groups",h,w)

def size_two():
    h=2**72*(4*2**100-3)+1
    P=2**172
    D=2**37*(4*3**43*2**57-3)
    w=P+D
    assert 200*D<P and w+872<h
    for add in (0,872):
        c=F((h+1)//2,h+add)+F(37*P,72*(w+add))-1
        b=F(2**171+1,h+add)+F(357*P,400*(w+add))-1
        assert min(c,b)>F(1,100)
    print("size two",h,w)

def pair_grid():
    # Integer checks of the sign identity and two fee comparisons.
    n=0
    for a in range(1,19):
        for b,c in product(range(1,a+1),repeat=2):
            for d in range(min(b,c)+1):
                v=a+b+c+d
                assert v*v*b*c-a*(b+d)*(c+d)*v == (v-a)*(v*b*c-v*a*d)
                if b*c<a*d:
                    assert (v-a)*b*c < d*(b*c+a*c+a*b)
                    assert a>d
                n+=1
    print("four-cell tests",n)

def small_ordinary():
    # Direct checks of (6) and (8) on every nonempty intersection-closed table
    # on up to four points. Counts do not enter either unrestricted proof.
    tables=parts=0
    for n in range(1,5):
        r=range(1<<n)
        for mask in range(1,1<<(1<<n)):
            rows=[i for i in r if (mask>>i)&1]
            if any(not ((mask>>(a&b))&1) for a in rows for b in rows):
                continue
            tables+=1
            for g in [[1<<i for i in range(n)]]+[
                [b, (1<<n)-1-b] for b in range(1,1<<(n-1))]:
                parts+=1
                allow=[sum(a for i,a in enumerate(g) if j>>i&1)
                       for j in range(1<<len(g))]
                U={x&a for x in rows for a in allow}
                k=sum(bool(x&a) for x in rows for a in g)
                m=len(rows)
                assert len(U)**(2*m)>=m**m*4**k
    assert tables==5096
    print("checked grouped deletion",tables,parts)
    for n in range(1,5):
        down=[]
        for mask in range(1<<(1<<n)):
            f={i for i in range(1<<n) if mask>>i&1}
            if all(a in f for i in f for a in submasks(i)):
                down.append(f)
        assert all((1<<n)*len(a&b)>=len(a)*len(b) for a in down for b in down)
    print("Harris-Kleitman through 4, downsets on 4:",len(down))

if __name__=="__main__":
    exact98()
    labelled()
    size_two()
    pair_grid()
    small_ordinary()
    print("all exact checks passed")
