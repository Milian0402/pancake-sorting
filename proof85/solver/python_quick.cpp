// Optional CPython entry point for a plain quick call. All validation,
// the word bound and the replay remain in the native solver.
#include "python_word.hpp"

static PyObject *direct(PyObject *data) {
    return pancake::python::checked(data, [](const int *x, int n, int *out, int capacity) noexcept {
        return pancake_quick(x, n, out, capacity, nullptr);
    });
}

// Bind the Python fallback once. Each callable owns its fallback reference,
// so separate imports never exchange module-global state.
static PyObject *quick(PyObject *fallback, PyObject *data) {
    PyObject *result = direct(data);
    if (result != Py_None && result != Py_NotImplemented)
        return result;
    PyObject *missed = result == Py_None ? Py_True : Py_False;
    Py_DECREF(result);
    return PyObject_CallFunctionObjArgs(fallback, data, missed, nullptr);
}

static PyObject *bind_fallback(PyObject *, PyObject *fallback) {
    if (!PyCallable_Check(fallback)) {
        PyErr_SetString(PyExc_TypeError, "Expected a callable fallback");
        return nullptr;
    }
    static PyMethodDef def = {
        "quick", quick, METH_O,
        "quick($self, data, /)\n--\n\n"
        "Return a checked, bounded word. Equivalent to sort(data, \"quick\")."};
    return PyCFunction_New(&def, fallback);
}

static PyMethodDef methods[] = {{"bind", bind_fallback, METH_O, nullptr},
                                {nullptr, nullptr, 0, nullptr}};
static PyModuleDef module = {PyModuleDef_HEAD_INIT,
                             "_pancake_quick",
                             nullptr,
                             -1,
                             methods,
                             nullptr,
                             nullptr,
                             nullptr,
                             nullptr};
PyMODINIT_FUNC PyInit__pancake_quick() {
    return PyModule_Create(&module);
}
