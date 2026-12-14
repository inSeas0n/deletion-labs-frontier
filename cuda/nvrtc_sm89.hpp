#pragma once
// Clean zero-toolkit NVRTC 13.0 + nvcuda.dll loader for RTX 4070 Ti SUPER (sm_89).
// Exact integer/deterministic compilation (no --use_fast_math).

#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace sm89 {

using CUdevice = int;
using CUcontext = void*;
using CUmodule = void*;
using CUfunction = void*;
using CUstream = void*;
using CUevent = void*;
using CUdeviceptr = uint64_t;
using nvrtcProgram = void*;

struct CudaApi {
    HMODULE h_builtins = nullptr;
    HMODULE h_nvrtc = nullptr;
    HMODULE h_cuda = nullptr;

    int (*nvrtcCreateProgram)(nvrtcProgram*, const char*, const char*, int, const char* const*, const char* const*) = nullptr;
    int (*nvrtcCompileProgram)(nvrtcProgram, int, const char* const*) = nullptr;
    int (*nvrtcGetProgramLogSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetProgramLog)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcGetCUBINSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetCUBIN)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcDestroyProgram)(nvrtcProgram*) = nullptr;

    int (*cuInit)(unsigned int) = nullptr;
    int (*cuDeviceGet)(CUdevice*, int) = nullptr;
    int (*cuDeviceGetName)(char*, int, CUdevice) = nullptr;
    int (*cuCtxCreate_v2)(CUcontext*, unsigned int, CUdevice) = nullptr;
    int (*cuCtxDestroy_v2)(CUcontext) = nullptr;
    int (*cuCtxSynchronize)() = nullptr;
    int (*cuModuleLoadData)(CUmodule*, const void*) = nullptr;
    int (*cuModuleGetFunction)(CUfunction*, CUmodule, const char*) = nullptr;
    int (*cuFuncGetAttribute)(int*, int, CUfunction) = nullptr;
    int (*cuMemAlloc_v2)(CUdeviceptr*, size_t) = nullptr;
    int (*cuMemFree_v2)(CUdeviceptr) = nullptr;
    int (*cuMemcpyHtoD_v2)(CUdeviceptr, const void*, size_t) = nullptr;
    int (*cuMemcpyDtoH_v2)(void*, CUdeviceptr, size_t) = nullptr;
    int (*cuMemsetD32_v2)(CUdeviceptr, unsigned int, size_t) = nullptr;
    int (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, CUstream, void**, void**) = nullptr;

    template <typename F>
    void load_sym(HMODULE m, const char* name, F& fn) {
        fn = reinterpret_cast<F>(GetProcAddress(m, name));
        if (!fn) {
            std::fprintf(stderr, "FATAL: missing symbol %s\n", name);
            std::exit(1);
        }
    }

    void init() {
        std::string nvrtc_dir;
        char env_buf[MAX_PATH] = {};
        DWORD n = GetEnvironmentVariableA("NVRTC_DIR", env_buf, MAX_PATH);
        if (n > 0 && n < MAX_PATH) {
            nvrtc_dir = std::string(env_buf);
        } else {
            n = GetEnvironmentVariableA("LOCALAPPDATA", env_buf, MAX_PATH);
            if (n > 0 && n < MAX_PATH) {
                nvrtc_dir = std::string(env_buf) + "\\Programs\\Ollama\\lib\\ollama\\cuda_v13";
            }
        }
        if (nvrtc_dir.empty()) {
            std::fprintf(stderr, "FATAL: set NVRTC_DIR or LOCALAPPDATA to locate CUDA 13 NVRTC DLLs\n");
            std::exit(1);
        }
        SetDllDirectoryA(nvrtc_dir.c_str());
        h_builtins = LoadLibraryA((nvrtc_dir + "\\nvrtc-builtins64_130.dll").c_str());
        h_nvrtc = LoadLibraryA((nvrtc_dir + "\\nvrtc64_130_0.dll").c_str());
        h_cuda = LoadLibraryA("nvcuda.dll");
        if (!h_builtins || !h_nvrtc || !h_cuda) {
            std::fprintf(stderr, "FATAL: failed loading NVRTC/nvcuda DLLs from %s\n", nvrtc_dir.c_str());
            std::exit(1);
        }
        load_sym(h_nvrtc, "nvrtcCreateProgram", nvrtcCreateProgram);
        load_sym(h_nvrtc, "nvrtcCompileProgram", nvrtcCompileProgram);
        load_sym(h_nvrtc, "nvrtcGetProgramLogSize", nvrtcGetProgramLogSize);
        load_sym(h_nvrtc, "nvrtcGetProgramLog", nvrtcGetProgramLog);
        load_sym(h_nvrtc, "nvrtcGetCUBINSize", nvrtcGetCUBINSize);
        load_sym(h_nvrtc, "nvrtcGetCUBIN", nvrtcGetCUBIN);
        load_sym(h_nvrtc, "nvrtcDestroyProgram", nvrtcDestroyProgram);

        load_sym(h_cuda, "cuInit", cuInit);
        load_sym(h_cuda, "cuDeviceGet", cuDeviceGet);
        load_sym(h_cuda, "cuDeviceGetName", cuDeviceGetName);
        load_sym(h_cuda, "cuCtxCreate_v2", cuCtxCreate_v2);
        load_sym(h_cuda, "cuCtxDestroy_v2", cuCtxDestroy_v2);
        load_sym(h_cuda, "cuCtxSynchronize", cuCtxSynchronize);
        load_sym(h_cuda, "cuModuleLoadData", cuModuleLoadData);
        load_sym(h_cuda, "cuModuleGetFunction", cuModuleGetFunction);
        load_sym(h_cuda, "cuFuncGetAttribute", cuFuncGetAttribute);
        load_sym(h_cuda, "cuMemAlloc_v2", cuMemAlloc_v2);
        load_sym(h_cuda, "cuMemFree_v2", cuMemFree_v2);
        load_sym(h_cuda, "cuMemcpyHtoD_v2", cuMemcpyHtoD_v2);
        load_sym(h_cuda, "cuMemcpyDtoH_v2", cuMemcpyDtoH_v2);
        load_sym(h_cuda, "cuMemsetD32_v2", cuMemsetD32_v2);
        load_sym(h_cuda, "cuLaunchKernel", cuLaunchKernel);
    }

    void check_cu(int rc, const char* what) const {
        if (rc != 0) {
            std::fprintf(stderr, "FATAL CUDA error %d at %s\n", rc, what);
            std::exit(1);
        }
    }

    std::vector<char> compile_cubin(const std::string& cu_source, const char* name,
                                    const std::vector<std::string>& extra_opts = {}) const {
        nvrtcProgram prog = nullptr;
        int rc = nvrtcCreateProgram(&prog, cu_source.c_str(), name, 0, nullptr, nullptr);
        if (rc != 0) {
            std::fprintf(stderr, "FATAL nvrtcCreateProgram rc=%d\n", rc);
            std::exit(1);
        }
        std::vector<std::string> opts = {"--gpu-architecture=sm_89"};
        for (const auto& o : extra_opts) opts.push_back(o);
        std::vector<const char*> c_opts;
        c_opts.reserve(opts.size());
        for (const auto& o : opts) c_opts.push_back(o.c_str());

        rc = nvrtcCompileProgram(prog, static_cast<int>(c_opts.size()), c_opts.data());
        size_t log_sz = 0;
        nvrtcGetProgramLogSize(prog, &log_sz);
        if (log_sz > 1) {
            std::string log(log_sz, '\0');
            nvrtcGetProgramLog(prog, log.data());
            if (rc != 0) {
                std::fprintf(stderr, "NVRTC compile failed (rc=%d):\n%s\n", rc, log.c_str());
                std::exit(1);
            }
        }
        if (rc != 0) {
            std::fprintf(stderr, "NVRTC compile failed rc=%d\n", rc);
            std::exit(1);
        }
        size_t cubin_sz = 0;
        nvrtcGetCUBINSize(prog, &cubin_sz);
        std::vector<char> cubin(cubin_sz);
        nvrtcGetCUBIN(prog, cubin.data());
        nvrtcDestroyProgram(&prog);
        return cubin;
    }
};

inline std::string read_text_file(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        std::fprintf(stderr, "FATAL: cannot read file %s\n", path.c_str());
        std::exit(1);
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

}  // namespace sm89
