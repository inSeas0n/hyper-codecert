#![forbid(unsafe_code)]

fn main() {
    println!("cargo:rerun-if-env-changed=HYPER_CODECERT_REBUILD_NONCE");
    for rel in [
        "../third_party/hyper/src/proto/h1/role.rs",
        "../third_party/hyper/src/proto/h1/decode.rs",
        "../third_party/hyper/src/headers.rs",
        "../third_party/h2/src/proto/streams/counts.rs",
        "../third_party/h2/src/proto/streams/recv.rs",
        "../third_party/h2/src/codec/framed_read.rs",
        "../third_party/http/src/header/value.rs",
        "../third_party/http/src/header/map.rs",
    ] {
        println!("cargo:rerun-if-changed={rel}");
    }
}
