cd output
for dir in */; do
    cd $dir
    echo $dir
        for file in `ls | grep ".run"` ; do
            echo $file
            ./$file
        done
    cd ..
done
