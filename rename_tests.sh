#!/bin/bash

cd input
OLD_EXT=$1
NEW_EXT=$2
for dir in */; do
    cd $dir
        for file in `ls | grep "\.$OLD_EXT$"` ; do
            mv $file "${file/.$OLD_EXT/.$NEW_EXT}"
        done
    cd ..
done