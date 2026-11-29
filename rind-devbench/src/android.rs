//! JNI entry points for ai.kixel.rindbench.Native.
use jni::JNIEnv;
use jni::objects::{JClass, JString};
use jni::sys::{jint, jstring};

fn s(env: &mut JNIEnv, v: String) -> jstring {
    env.new_string(v)
        .map(|j| j.into_raw())
        .unwrap_or(std::ptr::null_mut())
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_catalog(
    mut env: JNIEnv,
    _c: JClass,
) -> jstring {
    let v = crate::catalog().to_string();
    s(&mut env, v)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_device(
    mut env: JNIEnv,
    _c: JClass,
) -> jstring {
    let v = crate::device::capabilities().to_string();
    s(&mut env, v)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_start(
    mut env: JNIEnv,
    _c: JClass,
    cfg: JString,
    fd: jint,
) -> jint {
    // The Java caller detached an owned connected descriptor, or passed -1.
    let collector = unsafe { crate::take_collector(fd) };
    let cfg: String = match env.get_string(&cfg) {
        Ok(v) => v.into(),
        Err(_) => return 2,
    };
    match crate::start_with_collector(&cfg, collector) {
        Ok(()) => 0,
        Err(e) => {
            crate::refused_now(&e);
            1
        }
    }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_status(
    mut env: JNIEnv,
    _c: JClass,
) -> jstring {
    let v = crate::status().to_string();
    s(&mut env, v)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_setKeysDir(
    mut env: JNIEnv,
    _c: JClass,
    path: JString,
) {
    if let Ok(path) = env.get_string(&path) {
        crate::set_benchmark_keys_dir(path.into());
    }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_ai_kixel_rindbench_Native_stop(_env: JNIEnv, _c: JClass) {
    crate::stop()
}
