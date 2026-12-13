// Bit i is set when labels i and (i+1) mod n are in different cyclic
// runs. Higher levels mark nonempty words. A prefix reversal changes
// at most two of these bits, even when it splits a run. At the native
// limit (two million labels) four levels end in one word.
class CyclicGaps {
    std::array<std::vector<uint64_t>, 4> bits;
    int n;

    int forward(int level, int x) const {
        const auto &v = bits[level];
        int i = x / 64;
        if (i >= int(v.size()))
            return -1;
        uint64_t word = v[i] & (~uint64_t(0) << (x % 64));
        if (word)
            return 64 * i + __builtin_ctzll(word);
        if (i + 1 == int(v.size()) || level + 1 == int(bits.size()))
            return -1;
        int j = forward(level + 1, i + 1);
        return j < 0 ? -1 : 64 * j + __builtin_ctzll(v[j]);
    }
    int backward(int level, int x) const {
        if (x < 0)
            return -1;
        const auto &v = bits[level];
        int i = x / 64;
        uint64_t word = v[i] & (~uint64_t(0) >> (63 - x % 64));
        if (word)
            return 64 * i + 63 - __builtin_clzll(word);
        if (!i || level + 1 == int(bits.size()))
            return -1;
        int j = backward(level + 1, i - 1);
        return j < 0 ? -1 : 64 * j + 63 - __builtin_clzll(v[j]);
    }

  public:
    explicit CyclicGaps(int size) : n(size) {
        if (size < 3)
            throw std::logic_error("cyclic index minimum");
        for (auto &v : bits) {
            v.assign((size + 63) / 64, ~uint64_t(0));
            v.back() >>= (64 - size % 64) % 64;
            size = int(v.size());
            if (size == 1)
                return;
        }
        throw std::logic_error("cyclic index limit");
    }
    void edge(int x, int y, bool missing) {
        if (!near(x, y, n))
            return;
        int i = next(x, 1, n) == y ? x : y;
        for (auto &v : bits) {
            auto &word = v[i / 64];
            bool old = word != 0;
            auto mask = uint64_t(1) << (i % 64);
            word = missing ? word | mask : word & ~mask;
            missing = word != 0;
            if (old == missing || v.size() == 1)
                break;
            i /= 64;
        }
    }
    template <class Seq> Run run(Seq &s, int i, int x) const {
        int left = backward(0, x - 1), right = forward(0, x);
        if (left < 0)
            left = backward(0, n - 1);
        if (right < 0)
            right = forward(0, 0);
        if (left < 0 || right < 0)
            throw std::logic_error("cyclic run without a boundary");
        left = next(left, 1, n);
        if (left == right)
            return {i, i + 1, x, x};
        bool increasing = (x != right) ? i + 1 < n && s.after(x, i) == next(x, 1, n)
                                       : i > 0 && s.before(x, i) == next(x, -1, n);
        int a = x - left + (x < left ? n : 0);
        int b = right - x + (right < x ? n : 0);
        return increasing ? Run{i - a, i + b + 1, left, right} : Run{i - b, i + a + 1, right, left};
    }
};
