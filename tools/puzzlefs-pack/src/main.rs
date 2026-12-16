// SPDX-License-Identifier: MPL-2.0

use std::env;
use std::process::ExitCode;

use puzzlefs_pack::{pack, tamper_image};

fn usage() -> &'static str {
    "usage:\n  puzzlefs-pack <input_rootfs_dir> <output_image.pzfs>\n  puzzlefs-pack --tamper <src_image.pzfs> <dest_image.pzfs> <path_in_image>"
}

fn run() -> Result<(), String> {
    let mut args = env::args_os();
    let _program = args.next();
    let Some(first) = args.next() else {
        return Err(usage().to_owned());
    };

    if first == "--tamper" {
        let Some(source) = args.next() else {
            return Err(usage().to_owned());
        };
        let Some(destination) = args.next() else {
            return Err(usage().to_owned());
        };
        let Some(path) = args.next() else {
            return Err(usage().to_owned());
        };
        if args.next().is_some() {
            return Err(usage().to_owned());
        }
        let path = path
            .to_str()
            .ok_or_else(|| "tamper path must be valid UTF-8".to_owned())?;
        let offset =
            tamper_image(&source, &destination, path).map_err(|error| error.to_string())?;
        println!("offset={offset}");
        return Ok(());
    }

    let Some(destination) = args.next() else {
        return Err(usage().to_owned());
    };
    if args.next().is_some() {
        return Err(usage().to_owned());
    }

    let summary = pack(&first, &destination).map_err(|error| error.to_string())?;
    println!(
        "wrote {} bytes: {} inodes, {} unique chunks",
        summary.disk_size, summary.inode_count, summary.unique_chunks
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("puzzlefs-pack: {error}");
            ExitCode::FAILURE
        }
    }
}
