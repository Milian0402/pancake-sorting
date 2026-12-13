#include "python_word.hpp"
#include "methods.hpp"
template <Method m> PyObject *timed(PyObject *, PyObject *data) {
    return pancake::python::checked(data, [](const int *x, int n, int *w, int cap) noexcept {
        if constexpr (m == Quick)
            return pancake_quick(x, n, w, cap, nullptr);
        if (n < 2)
            return 0;
        try {
            return compare(m, true, x, n, w);
        } catch (...) {
            return int(PANCAKE_INTERNAL);
        }
    });
}
static PyMethodDef methods[] = {{"gates", timed<GP>, METH_O, nullptr},
                                {"chitturi", timed<Chitturi>, METH_O, nullptr},
                                {"quick", timed<Quick>, METH_O, nullptr},
                                {nullptr, nullptr, 0, nullptr}};
static PyModuleDef module = {PyModuleDef_HEAD_INIT,
                             "_pancake_reference",
                             nullptr,
                             -1,
                             methods,
                             nullptr,
                             nullptr,
                             nullptr,
                             nullptr};
PyMODINIT_FUNC PyInit__pancake_reference() {
    return PyModule_Create(&module);
}
