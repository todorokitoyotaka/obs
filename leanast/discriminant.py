"""Check the discriminant criterion of LEAN_AST.md section 4 on many quadratics.

b_m = sum_{d|m} (-1)^Omega(d) A_{m/d}, where A_m counts roots of x^2+bx+c mod m.
Claim: b is character-valued iff the discriminant is fundamental, and then
b_m is the Kronecker symbol. Otherwise b_{p^2} = p (odd p, p^2 | disc) or b_4 = 2.
"""

N = 300


def squarefree(n):
    n = abs(n)
    return n > 0 and all(n % (k*k) for k in range(2, int(n**0.5)+1))


def fundamental(disc):
    if disc % 4 == 1:
        return squarefree(disc)
    return disc % 4 == 0 and (disc//4) % 4 in (2, 3) and squarefree(disc//4)


def primes(n):
    out, p = [], 2
    while n > 1:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    return out


def kronecker(disc, n):
    value = 1
    for p in primes(n):
        if p == 2:
            value *= 0 if disc % 2 == 0 else (1 if disc % 8 in (1, 7) else -1)
        else:
            e = pow(disc % p, (p-1)//2, p)
            value *= -1 if e == p-1 else e
    return value


def transformed(b, c):
    A = [0] + [sum((x*x+b*x+c) % m == 0 for x in range(m)) for m in range(1, N+1)]
    out = [0]*(N+1)
    for d in range(1, N+1):
        sign = (-1)**len(primes(d))
        for e in range(1, N//d+1):
            out[d*e] += sign*A[e]
    return out


def main():
    tally = {True: 0, False: 0}
    for b in range(-4, 5):
        for c in range(-12, 13):
            disc = b*b - 4*c
            seq = transformed(b, c)
            fund = fundamental(disc)
            tally[fund] += 1
            if fund:
                assert all(seq[n] == kronecker(disc, n) for n in range(1, N+1)), (b, c)
            else:
                odd = [p for p in range(3, 18, 2) if primes(p) == [p] and disc % (p*p) == 0]
                assert odd or disc % 4 == 0, (b, c)
                assert all(seq[p*p] == p for p in odd if p*p <= N), (b, c)
                if not odd:
                    assert seq[4] == 2, (b, c)
                assert any(abs(y) > 1 for y in seq), (b, c)
    print(f"{tally[True]} fundamental: b_m = Kronecker for m <= {N}. "
          f"{tally[False]} others: some b_(p^2) >= 2.")


if __name__ == "__main__":
    main()
