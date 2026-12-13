from ctypes import CDLL, POINTER, c_int, c_uint, c_longlong

f = CDLL("./signed.dylib").getpath
f.argtypes = [POINTER(c_int), c_int, c_uint, c_int, c_longlong, POINTER(c_int)]


def path(t, free, d, limit=500000):
    out = (c_int * 36)()
    assert len(t) < 30 and d < 35
    v = f((c_int * len(t))(*t), len(t), sum(1 << j for j in free), d, limit, out)
    if v < 0:
        return v
    word = out[:v]
    u = list(t)
    for k in word:
        u[:k] = [abs(x) if abs(x) in free else -x for x in u[:k][::-1]]
    assert u == list(range(1, len(t) + 1)) and len(word) <= d
    return word
