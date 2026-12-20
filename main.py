import os
import sys

_cache = {}
POP = [bin(x).count("1") for x in range(256)]
LO = [((x & -x).bit_length() if x else 0) for x in range(256)]
HI = [x.bit_length() for x in range(256)]


def structures(n):
    got = _cache.get(n)
    if got is not None:
        return got
    m = n * n
    peers = []
    for i in range(m):
        r, c = divmod(i, n)
        ps = [r * n + cc for cc in range(n) if cc != c]
        ps += [rr * n + c for rr in range(n) if rr != r]
        peers.append(tuple(ps))
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    got = (tuple(peers), tuple(units), (1 << n) - 1)
    _cache[n] = got
    return got


def solve_one(n, givens, ineqs):
    peers, units, full = structures(n)
    m = n * n
    gt = [[] for _ in range(m)]
    lt = [[] for _ in range(m)]
    degree = [0] * m
    for a, b in ineqs:
        gt[a].append(b)
        lt[b].append(a)
        degree[a] += 1
        degree[b] += 1
    gt = [tuple(x) for x in gt]
    lt = [tuple(x) for x in lt]

    def propagate(dom, stack, hidden_scan=True, peers=peers, units=units, full=full, m=m, n=n, gt=gt, lt=lt, LO=LO, HI=HI):
        inq = bytearray(m)
        for i in stack:
            inq[i] = 1
        last_lo = bytearray(m)
        last_hi = bytearray(m)
        done_single = bytearray(m)
        while True:
            while stack:
                i = stack.pop()
                inq[i] = 0
                mi = dom[i]
                if mi == 0:
                    return False
                if mi & (mi - 1) == 0 and not done_single[i]:
                    done_single[i] = 1
                    for p in peers[i]:
                        mp = dom[p]
                        if mp & mi:
                            mp ^= mi
                            if mp == 0:
                                return False
                            dom[p] = mp
                            if not inq[p]:
                                inq[p] = 1
                                stack.append(p)
                lo = LO[mi]
                if lo != last_lo[i]:
                    last_lo[i] = lo
                    if lo > 1 and gt[i]:
                        allowed = full ^ ((1 << lo) - 1)
                        for g in gt[i]:
                            mg = dom[g]
                            nmg = mg & allowed
                            if nmg != mg:
                                if nmg == 0:
                                    return False
                                dom[g] = nmg
                                if not inq[g]:
                                    inq[g] = 1
                                    stack.append(g)
                hi = HI[mi]
                if hi != last_hi[i]:
                    last_hi[i] = hi
                    if hi < n and lt[i]:
                        allowed = (1 << (hi - 1)) - 1
                        for s in lt[i]:
                            ms = dom[s]
                            nms = ms & allowed
                            if nms != ms:
                                if nms == 0:
                                    return False
                                dom[s] = nms
                                if not inq[s]:
                                    inq[s] = 1
                                    stack.append(s)
            changed = False
            for unit in units if hidden_scan else ():
                once = 0
                twice = 0
                singles = 0
                for i in unit:
                    mi = dom[i]
                    twice |= once & mi
                    once |= mi
                    if mi & (mi - 1) == 0:
                        singles |= mi
                if once != full:
                    return False
                hidden = once & ~twice & ~singles
                while hidden:
                    bit = hidden & -hidden
                    hidden ^= bit
                    for i in unit:
                        if dom[i] & bit:
                            dom[i] = bit
                            if not inq[i]:
                                inq[i] = 1
                                stack.append(i)
                            changed = True
                            break
            if not changed:
                return True

    budget = [0]

    def search(dom, m=m, degree=degree, POP=POP, propagate=propagate, budget=budget):
        if budget[0]:
            budget[0] -= 1
            if budget[0] == 0:
                raise TimeoutError
        best = -1
        best_size = 99
        best_deg = -1
        for i in range(m):
            size = POP[dom[i]]
            if size > 1 and (size < best_size or (size == best_size and degree[i] > best_deg)):
                best = i
                best_size = size
                best_deg = degree[i]
        if best < 0:
            return dom
        mask = dom[best]
        while mask:
            bit = mask & -mask
            mask ^= bit
            child = dom[:]
            child[best] = bit
            if propagate(child, [best]):
                got = search(child)
                if got is not None:
                    return got
        return None

    def probe(dom, hidden_scan, passes):
        for _ in range(passes):
            removed = []
            for i in range(m):
                mask = dom[i]
                if mask & (mask - 1) == 0:
                    continue
                mm = mask
                while mm:
                    bit = mm & -mm
                    mm ^= bit
                    child = dom[:]
                    child[i] = bit
                    if not propagate(child, [i], hidden_scan):
                        dom[i] ^= bit
                        removed.append(i)
                        if dom[i] == 0:
                            return False
            if not removed:
                return True
            if not propagate(dom, removed):
                return False
        return True

    dom = [full] * m
    stack = []
    for i, v in enumerate(givens):
        if v:
            dom[i] = 1 << (v - 1)
            stack.append(i)
    for a, b in ineqs:
        stack.append(a)
        stack.append(b)
    if not propagate(dom, stack):
        return dom
    budget[0] = 40
    try:
        solved = search(dom)
        return solved if solved is not None else dom
    except TimeoutError:
        pass
    if not probe(dom, False, 1):
        return dom
    budget[0] = 250
    try:
        solved = search(dom)
        return solved if solved is not None else dom
    except TimeoutError:
        pass
    budget[0] = 0
    if not probe(dom, True, 8):
        return dom
    solved = search(dom)
    return solved if solved is not None else dom


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = None
    data = None
    try:
        names = [x for x in os.listdir(in_dir) if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join(in_dir, name), "rb") as f:
            data = f.read()
    else:
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    pos = 0
    t = nums[pos]
    pos += 1
    out_lines = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        m = n * n
        givens = nums[pos:pos + m]
        pos += m
        ineqs = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos], nums[pos + 1], nums[pos + 2], nums[pos + 3]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        solved = solve_one(n, givens, ineqs)
        for r in range(n):
            base = r * n
            out_lines.append(" ".join(str(solved[base + c].bit_length()) for c in range(n)))
    text = "\n".join(out_lines) + "\n"
    if name is not None:
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
