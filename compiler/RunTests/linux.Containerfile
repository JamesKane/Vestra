# `vestrac` on Linux, for Apple's `container` (docs/03-roadmap.md). From the
# root of the repository:
#
#     container build -t vestra-linux -f compiler/RunTests/linux.Containerfile compiler/RunTests
#
# Copy the source inside the container before building, and then run the suites
# there as on any host. `zig` is not installed, so what links for Linux through
# it is skipped.
FROM swift:6.4-noble
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl gnupg python3 build-essential \
 && curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key | gpg --dearmor -o /usr/share/keyrings/llvm.gpg \
 && echo "deb [signed-by=/usr/share/keyrings/llvm.gpg] http://apt.llvm.org/noble/ llvm-toolchain-noble-23 main" > /etc/apt/sources.list.d/llvm.list \
 && apt-get update && apt-get install -y --no-install-recommends llvm-23-dev clang-23 lld-23 libzstd-dev zlib1g-dev \
    qemu-system-arm qemu-system-misc qemu-system-x86 qemu-efi-aarch64 ovmf
ENV LLVM_PREFIX=/usr/lib/llvm-23 LLVM_BIN=/usr/lib/llvm-23/bin
