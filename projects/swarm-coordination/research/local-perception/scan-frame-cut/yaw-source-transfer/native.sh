#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
while IFS=$'\t' read -r path hash; do
  test "$(git hash-object "$root/$path")" = "$hash"
done < "$here/TF_PINS.tsv"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build"/{rcutils,builtin_interfaces/msg,geometry_msgs/msg}
cat > "$build/msgs.hpp" <<'H'
#pragma once
#include <cstdint>
#include <string>
namespace builtin_interfaces::msg { struct Time { int32_t sec{}; uint32_t nanosec{}; }; }
namespace geometry_msgs::msg {
struct Vector3 { double x{},y{},z{}; };
struct Quaternion { double x{},y{},z{},w{1}; };
struct Header { builtin_interfaces::msg::Time stamp; std::string frame_id; };
struct Transform { Vector3 translation; Quaternion rotation; };
struct TransformStamped { Header header; std::string child_frame_id; Transform transform; };
struct Twist { Vector3 linear,angular; };
struct VelocityStamped { Header header; std::string body_frame_id; Twist velocity; };
}
H
for f in builtin_interfaces/msg/time.hpp geometry_msgs/msg/{transform,transform_stamped,velocity_stamped}.hpp; do
  printf '#include "msgs.hpp"\n' > "$build/$f"
done
cat > "$build/rcutils/logging_macros.h" <<'H'
#pragma once
#define RCUTILS_LOG_WARN_THROTTLE(...) ((void)0)
#define RCUTILS_LOG_WARN(...) ((void)0)
#define RCUTILS_LOG_ERROR(...) ((void)0)
H
cat > "$build/rcutils/snprintf.h" <<'H'
#pragma once
#include <cstdio>
#define rcutils_snprintf std::snprintf
H
cat > "$build/rcutils/strerror.h" <<'H'
#pragma once
inline void rcutils_strerror(char *s, int n) { if (n) *s=0; }
H
g++ -std=c++17 -O2 -pthread -I"$build" -I"$root/tf2/include" \
  "$root/tf2/src/"{buffer_core,cache,static_cache,time,exceptions}.cpp "$here/native.cpp" -o "$build/probe"
"$build/probe"
