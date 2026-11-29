import PrimeData
import PathData
import Span
namespace PathChecks
open TwoCoreSpan
set_option maxRecDepth 90000
set_option maxHeartbeats 0
open TwoCoreRecords TwoCoreData TwoCorePaths
def current (i : ℕ) : Bool :=
  let w := 2101+2*i
  let k := recordSlot i
  if TwoCorePrimeTable.trial w then verifies allowed w 2 (layer1 k) && verifies allowed w 4 (layer2 k) && verifies allowed w 8 (layer3 k) else true
private theorem part0 : span current 0 128=true := by decide +kernel
private theorem part128 : span current 128 128=true := by decide +kernel
private theorem part256 : span current 256 128=true := by decide +kernel
private theorem part384 : span current 384 128=true := by decide +kernel
private theorem part512 : span current 512 128=true := by decide +kernel
private theorem part640 : span current 640 128=true := by decide +kernel
private theorem part768 : span current 768 128=true := by decide +kernel
private theorem part896 : span current 896 128=true := by decide +kernel
private theorem part1024 : span current 1024 128=true := by decide +kernel
private theorem part1152 : span current 1152 128=true := by decide +kernel
private theorem part1280 : span current 1280 128=true := by decide +kernel
private theorem part1408 : span current 1408 128=true := by decide +kernel
private theorem part1536 : span current 1536 128=true := by decide +kernel
private theorem part1664 : span current 1664 128=true := by decide +kernel
private theorem part1792 : span current 1792 128=true := by decide +kernel
private theorem part1920 : span current 1920 128=true := by decide +kernel
private theorem part2048 : span current 2048 128=true := by decide +kernel
private theorem part2176 : span current 2176 128=true := by decide +kernel
private theorem part2304 : span current 2304 128=true := by decide +kernel
private theorem part2432 : span current 2432 128=true := by decide +kernel
private theorem part2560 : span current 2560 128=true := by decide +kernel
private theorem part2688 : span current 2688 128=true := by decide +kernel
private theorem part2816 : span current 2816 128=true := by decide +kernel
private theorem part2944 : span current 2944 128=true := by decide +kernel
private theorem part3072 : span current 3072 128=true := by decide +kernel
private theorem part3200 : span current 3200 128=true := by decide +kernel
private theorem part3328 : span current 3328 128=true := by decide +kernel
private theorem part3456 : span current 3456 128=true := by decide +kernel
private theorem part3584 : span current 3584 128=true := by decide +kernel
private theorem part3712 : span current 3712 128=true := by decide +kernel
private theorem part3840 : span current 3840 128=true := by decide +kernel
private theorem part3968 : span current 3968 128=true := by decide +kernel
private theorem part4096 : span current 4096 128=true := by decide +kernel
private theorem part4224 : span current 4224 128=true := by decide +kernel
private theorem part4352 : span current 4352 128=true := by decide +kernel
private theorem part4480 : span current 4480 128=true := by decide +kernel
private theorem part4608 : span current 4608 128=true := by decide +kernel
private theorem part4736 : span current 4736 128=true := by decide +kernel
private theorem part4864 : span current 4864 128=true := by decide +kernel
private theorem part4992 : span current 4992 128=true := by decide +kernel
private theorem part5120 : span current 5120 128=true := by decide +kernel
private theorem part5248 : span current 5248 128=true := by decide +kernel
private theorem part5376 : span current 5376 128=true := by decide +kernel
private theorem part5504 : span current 5504 128=true := by decide +kernel
private theorem part5632 : span current 5632 128=true := by decide +kernel
private theorem part5760 : span current 5760 128=true := by decide +kernel
private theorem part5888 : span current 5888 128=true := by decide +kernel
private theorem part6016 : span current 6016 128=true := by decide +kernel
private theorem part6144 : span current 6144 128=true := by decide +kernel
private theorem part6272 : span current 6272 128=true := by decide +kernel
private theorem part6400 : span current 6400 128=true := by decide +kernel
private theorem part6528 : span current 6528 128=true := by decide +kernel
private theorem part6656 : span current 6656 128=true := by decide +kernel
private theorem part6784 : span current 6784 128=true := by decide +kernel
private theorem part6912 : span current 6912 128=true := by decide +kernel
private theorem part7040 : span current 7040 128=true := by decide +kernel
private theorem part7168 : span current 7168 128=true := by decide +kernel
private theorem part7296 : span current 7296 128=true := by decide +kernel
private theorem part7424 : span current 7424 128=true := by decide +kernel
private theorem part7552 : span current 7552 128=true := by decide +kernel
private theorem part7680 : span current 7680 128=true := by decide +kernel
private theorem part7808 : span current 7808 128=true := by decide +kernel
private theorem part7936 : span current 7936 128=true := by decide +kernel
private theorem part8064 : span current 8064 128=true := by decide +kernel
private theorem part8192 : span current 8192 128=true := by decide +kernel
private theorem part8320 : span current 8320 128=true := by decide +kernel
private theorem part8448 : span current 8448 128=true := by decide +kernel
private theorem part8576 : span current 8576 128=true := by decide +kernel
private theorem part8704 : span current 8704 128=true := by decide +kernel
private theorem part8832 : span current 8832 128=true := by decide +kernel
private theorem part8960 : span current 8960 128=true := by decide +kernel
private theorem part9088 : span current 9088 128=true := by decide +kernel
private theorem part9216 : span current 9216 128=true := by decide +kernel
private theorem part9344 : span current 9344 128=true := by decide +kernel
private theorem part9472 : span current 9472 128=true := by decide +kernel
private theorem part9600 : span current 9600 128=true := by decide +kernel
private theorem part9728 : span current 9728 128=true := by decide +kernel
private theorem part9856 : span current 9856 128=true := by decide +kernel
private theorem part9984 : span current 9984 128=true := by decide +kernel
private theorem part10112 : span current 10112 128=true := by decide +kernel
private theorem part10240 : span current 10240 128=true := by decide +kernel
private theorem part10368 : span current 10368 128=true := by decide +kernel
private theorem part10496 : span current 10496 128=true := by decide +kernel
private theorem part10624 : span current 10624 128=true := by decide +kernel
private theorem part10752 : span current 10752 128=true := by decide +kernel
private theorem part10880 : span current 10880 128=true := by decide +kernel
private theorem part11008 : span current 11008 128=true := by decide +kernel
private theorem part11136 : span current 11136 128=true := by decide +kernel
private theorem part11264 : span current 11264 128=true := by decide +kernel
private theorem part11392 : span current 11392 53=true := by decide +kernel
private theorem j0_0 : span current 0 256=true := append _ 0 128 128 part0 part128
private theorem j0_256 : span current 256 256=true := append _ 256 128 128 part256 part384
private theorem j0_512 : span current 512 256=true := append _ 512 128 128 part512 part640
private theorem j0_768 : span current 768 256=true := append _ 768 128 128 part768 part896
private theorem j0_1024 : span current 1024 256=true := append _ 1024 128 128 part1024 part1152
private theorem j0_1280 : span current 1280 256=true := append _ 1280 128 128 part1280 part1408
private theorem j0_1536 : span current 1536 256=true := append _ 1536 128 128 part1536 part1664
private theorem j0_1792 : span current 1792 256=true := append _ 1792 128 128 part1792 part1920
private theorem j0_2048 : span current 2048 256=true := append _ 2048 128 128 part2048 part2176
private theorem j0_2304 : span current 2304 256=true := append _ 2304 128 128 part2304 part2432
private theorem j0_2560 : span current 2560 256=true := append _ 2560 128 128 part2560 part2688
private theorem j0_2816 : span current 2816 256=true := append _ 2816 128 128 part2816 part2944
private theorem j0_3072 : span current 3072 256=true := append _ 3072 128 128 part3072 part3200
private theorem j0_3328 : span current 3328 256=true := append _ 3328 128 128 part3328 part3456
private theorem j0_3584 : span current 3584 256=true := append _ 3584 128 128 part3584 part3712
private theorem j0_3840 : span current 3840 256=true := append _ 3840 128 128 part3840 part3968
private theorem j0_4096 : span current 4096 256=true := append _ 4096 128 128 part4096 part4224
private theorem j0_4352 : span current 4352 256=true := append _ 4352 128 128 part4352 part4480
private theorem j0_4608 : span current 4608 256=true := append _ 4608 128 128 part4608 part4736
private theorem j0_4864 : span current 4864 256=true := append _ 4864 128 128 part4864 part4992
private theorem j0_5120 : span current 5120 256=true := append _ 5120 128 128 part5120 part5248
private theorem j0_5376 : span current 5376 256=true := append _ 5376 128 128 part5376 part5504
private theorem j0_5632 : span current 5632 256=true := append _ 5632 128 128 part5632 part5760
private theorem j0_5888 : span current 5888 256=true := append _ 5888 128 128 part5888 part6016
private theorem j0_6144 : span current 6144 256=true := append _ 6144 128 128 part6144 part6272
private theorem j0_6400 : span current 6400 256=true := append _ 6400 128 128 part6400 part6528
private theorem j0_6656 : span current 6656 256=true := append _ 6656 128 128 part6656 part6784
private theorem j0_6912 : span current 6912 256=true := append _ 6912 128 128 part6912 part7040
private theorem j0_7168 : span current 7168 256=true := append _ 7168 128 128 part7168 part7296
private theorem j0_7424 : span current 7424 256=true := append _ 7424 128 128 part7424 part7552
private theorem j0_7680 : span current 7680 256=true := append _ 7680 128 128 part7680 part7808
private theorem j0_7936 : span current 7936 256=true := append _ 7936 128 128 part7936 part8064
private theorem j0_8192 : span current 8192 256=true := append _ 8192 128 128 part8192 part8320
private theorem j0_8448 : span current 8448 256=true := append _ 8448 128 128 part8448 part8576
private theorem j0_8704 : span current 8704 256=true := append _ 8704 128 128 part8704 part8832
private theorem j0_8960 : span current 8960 256=true := append _ 8960 128 128 part8960 part9088
private theorem j0_9216 : span current 9216 256=true := append _ 9216 128 128 part9216 part9344
private theorem j0_9472 : span current 9472 256=true := append _ 9472 128 128 part9472 part9600
private theorem j0_9728 : span current 9728 256=true := append _ 9728 128 128 part9728 part9856
private theorem j0_9984 : span current 9984 256=true := append _ 9984 128 128 part9984 part10112
private theorem j0_10240 : span current 10240 256=true := append _ 10240 128 128 part10240 part10368
private theorem j0_10496 : span current 10496 256=true := append _ 10496 128 128 part10496 part10624
private theorem j0_10752 : span current 10752 256=true := append _ 10752 128 128 part10752 part10880
private theorem j0_11008 : span current 11008 256=true := append _ 11008 128 128 part11008 part11136
private theorem j0_11264 : span current 11264 181=true := append _ 11264 128 53 part11264 part11392
private theorem j1_0 : span current 0 512=true := append _ 0 256 256 j0_0 j0_256
private theorem j1_512 : span current 512 512=true := append _ 512 256 256 j0_512 j0_768
private theorem j1_1024 : span current 1024 512=true := append _ 1024 256 256 j0_1024 j0_1280
private theorem j1_1536 : span current 1536 512=true := append _ 1536 256 256 j0_1536 j0_1792
private theorem j1_2048 : span current 2048 512=true := append _ 2048 256 256 j0_2048 j0_2304
private theorem j1_2560 : span current 2560 512=true := append _ 2560 256 256 j0_2560 j0_2816
private theorem j1_3072 : span current 3072 512=true := append _ 3072 256 256 j0_3072 j0_3328
private theorem j1_3584 : span current 3584 512=true := append _ 3584 256 256 j0_3584 j0_3840
private theorem j1_4096 : span current 4096 512=true := append _ 4096 256 256 j0_4096 j0_4352
private theorem j1_4608 : span current 4608 512=true := append _ 4608 256 256 j0_4608 j0_4864
private theorem j1_5120 : span current 5120 512=true := append _ 5120 256 256 j0_5120 j0_5376
private theorem j1_5632 : span current 5632 512=true := append _ 5632 256 256 j0_5632 j0_5888
private theorem j1_6144 : span current 6144 512=true := append _ 6144 256 256 j0_6144 j0_6400
private theorem j1_6656 : span current 6656 512=true := append _ 6656 256 256 j0_6656 j0_6912
private theorem j1_7168 : span current 7168 512=true := append _ 7168 256 256 j0_7168 j0_7424
private theorem j1_7680 : span current 7680 512=true := append _ 7680 256 256 j0_7680 j0_7936
private theorem j1_8192 : span current 8192 512=true := append _ 8192 256 256 j0_8192 j0_8448
private theorem j1_8704 : span current 8704 512=true := append _ 8704 256 256 j0_8704 j0_8960
private theorem j1_9216 : span current 9216 512=true := append _ 9216 256 256 j0_9216 j0_9472
private theorem j1_9728 : span current 9728 512=true := append _ 9728 256 256 j0_9728 j0_9984
private theorem j1_10240 : span current 10240 512=true := append _ 10240 256 256 j0_10240 j0_10496
private theorem j1_10752 : span current 10752 512=true := append _ 10752 256 256 j0_10752 j0_11008
private theorem j2_0 : span current 0 1024=true := append _ 0 512 512 j1_0 j1_512
private theorem j2_1024 : span current 1024 1024=true := append _ 1024 512 512 j1_1024 j1_1536
private theorem j2_2048 : span current 2048 1024=true := append _ 2048 512 512 j1_2048 j1_2560
private theorem j2_3072 : span current 3072 1024=true := append _ 3072 512 512 j1_3072 j1_3584
private theorem j2_4096 : span current 4096 1024=true := append _ 4096 512 512 j1_4096 j1_4608
private theorem j2_5120 : span current 5120 1024=true := append _ 5120 512 512 j1_5120 j1_5632
private theorem j2_6144 : span current 6144 1024=true := append _ 6144 512 512 j1_6144 j1_6656
private theorem j2_7168 : span current 7168 1024=true := append _ 7168 512 512 j1_7168 j1_7680
private theorem j2_8192 : span current 8192 1024=true := append _ 8192 512 512 j1_8192 j1_8704
private theorem j2_9216 : span current 9216 1024=true := append _ 9216 512 512 j1_9216 j1_9728
private theorem j2_10240 : span current 10240 1024=true := append _ 10240 512 512 j1_10240 j1_10752
private theorem j3_0 : span current 0 2048=true := append _ 0 1024 1024 j2_0 j2_1024
private theorem j3_2048 : span current 2048 2048=true := append _ 2048 1024 1024 j2_2048 j2_3072
private theorem j3_4096 : span current 4096 2048=true := append _ 4096 1024 1024 j2_4096 j2_5120
private theorem j3_6144 : span current 6144 2048=true := append _ 6144 1024 1024 j2_6144 j2_7168
private theorem j3_8192 : span current 8192 2048=true := append _ 8192 1024 1024 j2_8192 j2_9216
private theorem j3_10240 : span current 10240 1205=true := append _ 10240 1024 181 j2_10240 j0_11264
private theorem j4_0 : span current 0 4096=true := append _ 0 2048 2048 j3_0 j3_2048
private theorem j4_4096 : span current 4096 4096=true := append _ 4096 2048 2048 j3_4096 j3_6144
private theorem j4_8192 : span current 8192 3253=true := append _ 8192 2048 1205 j3_8192 j3_10240
private theorem j5_0 : span current 0 8192=true := append _ 0 4096 4096 j4_0 j4_4096
private theorem j6_0 : span current 0 11445=true := append _ 0 8192 3253 j5_0 j4_8192
theorem certified : span current 0 11445=true := j6_0
#print axioms certified
end PathChecks
