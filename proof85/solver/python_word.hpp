#pragma once
#include <Python.h>
#include "limits.hpp"
#include "pancakes.h"
#include <memory>
#include <new>

// Fast conversion for exact lists and tuples on CPython. Never hold a
// reference to a caller's element across the native call. Other iterables
// and misses use the ordinary Python dispatcher.
namespace pancake::python {
template <class Solve> PyObject *checked(PyObject *data, Solve solve) {
    if (!PyList_CheckExact(data) && !PyTuple_CheckExact(data))
        Py_RETURN_NOTIMPLEMENTED;
    const auto size = PySequence_Fast_GET_SIZE(data);
    if (size > scale::scaleLimit)
        Py_RETURN_NOTIMPLEMENTED;
    const int n = int(size);
    const int cap = 2 * n + 32;
    int local[3 * 128 + 32];
    std::unique_ptr<int[]> storage(n > 128 ? new (std::nothrow) int[n + cap] : nullptr);
    if (n > 128 && !storage)
        return PyErr_NoMemory();
    int *p = n > 128 ? storage.get() : local;
    int *out = p + n;
    PyObject **values = PySequence_Fast_ITEMS(data);
    for (int j = 0; j < n; ++j) {
        PyObject *v = values[j];
        int overflow = 0;
        long x = PyLong_CheckExact(v) ? PyLong_AsLongAndOverflow(v, &overflow) : -1;
        if (overflow || x < 0 || x >= n) {
            PyErr_SetString(PyExc_ValueError, "Labels must be integers between 0 and n-1");
            return nullptr;
        }
        p[j] = int(x);
    }
    int k;
    if (n < 256)
        k = solve(p, n, out, cap);
    else {
        Py_BEGIN_ALLOW_THREADS
        k = solve(p, n, out, cap);
        Py_END_ALLOW_THREADS
    }
    if (k == PANCAKE_MISS || k == PANCAKE_RANGE)
        Py_RETURN_NONE;
    if (k == PANCAKE_INVALID) {
        PyErr_SetString(PyExc_ValueError, "Use each label exactly once");
        return nullptr;
    }
    if (k < 0 || k > cap) {
        PyErr_Format(PyExc_RuntimeError, "Native check failed (%d)", k);
        return nullptr;
    }
    PyObject *result = PyList_New(k);
    if (!result)
        return nullptr;
    for (int j = 0; j < k; ++j) {
        PyObject *value = PyLong_FromLong(out[j]);
        if (!value) {
            Py_DECREF(result);
            return nullptr;
        }
        PyList_SET_ITEM(result, j, value);
    }
    return result;
}
} // namespace pancake::python
