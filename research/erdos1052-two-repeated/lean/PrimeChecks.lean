import PrimeData
import Span
namespace PrimeChecks
open TwoCoreSpan
set_option maxRecDepth 90000
set_option maxHeartbeats 0
open TwoCorePrimeTable TwoCoreData
def current (i : ℕ) := valid allowed (entry i)
private theorem part0 : span current 0 48=true := by decide +kernel
private theorem part48 : span current 48 48=true := by decide +kernel
private theorem part96 : span current 96 48=true := by decide +kernel
private theorem part144 : span current 144 48=true := by decide +kernel
private theorem part192 : span current 192 48=true := by decide +kernel
private theorem part240 : span current 240 48=true := by decide +kernel
private theorem part288 : span current 288 48=true := by decide +kernel
private theorem part336 : span current 336 48=true := by decide +kernel
private theorem part384 : span current 384 48=true := by decide +kernel
private theorem part432 : span current 432 48=true := by decide +kernel
private theorem part480 : span current 480 48=true := by decide +kernel
private theorem part528 : span current 528 48=true := by decide +kernel
private theorem part576 : span current 576 48=true := by decide +kernel
private theorem part624 : span current 624 48=true := by decide +kernel
private theorem part672 : span current 672 48=true := by decide +kernel
private theorem part720 : span current 720 48=true := by decide +kernel
private theorem part768 : span current 768 48=true := by decide +kernel
private theorem part816 : span current 816 48=true := by decide +kernel
private theorem part864 : span current 864 48=true := by decide +kernel
private theorem part912 : span current 912 48=true := by decide +kernel
private theorem part960 : span current 960 48=true := by decide +kernel
private theorem part1008 : span current 1008 48=true := by decide +kernel
private theorem part1056 : span current 1056 48=true := by decide +kernel
private theorem part1104 : span current 1104 48=true := by decide +kernel
private theorem part1152 : span current 1152 48=true := by decide +kernel
private theorem part1200 : span current 1200 48=true := by decide +kernel
private theorem part1248 : span current 1248 48=true := by decide +kernel
private theorem part1296 : span current 1296 48=true := by decide +kernel
private theorem part1344 : span current 1344 48=true := by decide +kernel
private theorem part1392 : span current 1392 48=true := by decide +kernel
private theorem part1440 : span current 1440 48=true := by decide +kernel
private theorem part1488 : span current 1488 48=true := by decide +kernel
private theorem part1536 : span current 1536 48=true := by decide +kernel
private theorem part1584 : span current 1584 48=true := by decide +kernel
private theorem part1632 : span current 1632 48=true := by decide +kernel
private theorem part1680 : span current 1680 48=true := by decide +kernel
private theorem part1728 : span current 1728 48=true := by decide +kernel
private theorem part1776 : span current 1776 48=true := by decide +kernel
private theorem part1824 : span current 1824 48=true := by decide +kernel
private theorem part1872 : span current 1872 48=true := by decide +kernel
private theorem part1920 : span current 1920 48=true := by decide +kernel
private theorem part1968 : span current 1968 48=true := by decide +kernel
private theorem part2016 : span current 2016 48=true := by decide +kernel
private theorem part2064 : span current 2064 48=true := by decide +kernel
private theorem part2112 : span current 2112 48=true := by decide +kernel
private theorem part2160 : span current 2160 48=true := by decide +kernel
private theorem part2208 : span current 2208 48=true := by decide +kernel
private theorem part2256 : span current 2256 48=true := by decide +kernel
private theorem part2304 : span current 2304 48=true := by decide +kernel
private theorem part2352 : span current 2352 14=true := by decide +kernel
private theorem j0_0 : span current 0 96=true := append _ 0 48 48 part0 part48
private theorem j0_96 : span current 96 96=true := append _ 96 48 48 part96 part144
private theorem j0_192 : span current 192 96=true := append _ 192 48 48 part192 part240
private theorem j0_288 : span current 288 96=true := append _ 288 48 48 part288 part336
private theorem j0_384 : span current 384 96=true := append _ 384 48 48 part384 part432
private theorem j0_480 : span current 480 96=true := append _ 480 48 48 part480 part528
private theorem j0_576 : span current 576 96=true := append _ 576 48 48 part576 part624
private theorem j0_672 : span current 672 96=true := append _ 672 48 48 part672 part720
private theorem j0_768 : span current 768 96=true := append _ 768 48 48 part768 part816
private theorem j0_864 : span current 864 96=true := append _ 864 48 48 part864 part912
private theorem j0_960 : span current 960 96=true := append _ 960 48 48 part960 part1008
private theorem j0_1056 : span current 1056 96=true := append _ 1056 48 48 part1056 part1104
private theorem j0_1152 : span current 1152 96=true := append _ 1152 48 48 part1152 part1200
private theorem j0_1248 : span current 1248 96=true := append _ 1248 48 48 part1248 part1296
private theorem j0_1344 : span current 1344 96=true := append _ 1344 48 48 part1344 part1392
private theorem j0_1440 : span current 1440 96=true := append _ 1440 48 48 part1440 part1488
private theorem j0_1536 : span current 1536 96=true := append _ 1536 48 48 part1536 part1584
private theorem j0_1632 : span current 1632 96=true := append _ 1632 48 48 part1632 part1680
private theorem j0_1728 : span current 1728 96=true := append _ 1728 48 48 part1728 part1776
private theorem j0_1824 : span current 1824 96=true := append _ 1824 48 48 part1824 part1872
private theorem j0_1920 : span current 1920 96=true := append _ 1920 48 48 part1920 part1968
private theorem j0_2016 : span current 2016 96=true := append _ 2016 48 48 part2016 part2064
private theorem j0_2112 : span current 2112 96=true := append _ 2112 48 48 part2112 part2160
private theorem j0_2208 : span current 2208 96=true := append _ 2208 48 48 part2208 part2256
private theorem j0_2304 : span current 2304 62=true := append _ 2304 48 14 part2304 part2352
private theorem j1_0 : span current 0 192=true := append _ 0 96 96 j0_0 j0_96
private theorem j1_192 : span current 192 192=true := append _ 192 96 96 j0_192 j0_288
private theorem j1_384 : span current 384 192=true := append _ 384 96 96 j0_384 j0_480
private theorem j1_576 : span current 576 192=true := append _ 576 96 96 j0_576 j0_672
private theorem j1_768 : span current 768 192=true := append _ 768 96 96 j0_768 j0_864
private theorem j1_960 : span current 960 192=true := append _ 960 96 96 j0_960 j0_1056
private theorem j1_1152 : span current 1152 192=true := append _ 1152 96 96 j0_1152 j0_1248
private theorem j1_1344 : span current 1344 192=true := append _ 1344 96 96 j0_1344 j0_1440
private theorem j1_1536 : span current 1536 192=true := append _ 1536 96 96 j0_1536 j0_1632
private theorem j1_1728 : span current 1728 192=true := append _ 1728 96 96 j0_1728 j0_1824
private theorem j1_1920 : span current 1920 192=true := append _ 1920 96 96 j0_1920 j0_2016
private theorem j1_2112 : span current 2112 192=true := append _ 2112 96 96 j0_2112 j0_2208
private theorem j2_0 : span current 0 384=true := append _ 0 192 192 j1_0 j1_192
private theorem j2_384 : span current 384 384=true := append _ 384 192 192 j1_384 j1_576
private theorem j2_768 : span current 768 384=true := append _ 768 192 192 j1_768 j1_960
private theorem j2_1152 : span current 1152 384=true := append _ 1152 192 192 j1_1152 j1_1344
private theorem j2_1536 : span current 1536 384=true := append _ 1536 192 192 j1_1536 j1_1728
private theorem j2_1920 : span current 1920 384=true := append _ 1920 192 192 j1_1920 j1_2112
private theorem j3_0 : span current 0 768=true := append _ 0 384 384 j2_0 j2_384
private theorem j3_768 : span current 768 768=true := append _ 768 384 384 j2_768 j2_1152
private theorem j3_1536 : span current 1536 768=true := append _ 1536 384 384 j2_1536 j2_1920
private theorem j4_0 : span current 0 1536=true := append _ 0 768 768 j3_0 j3_768
private theorem j4_1536 : span current 1536 830=true := append _ 1536 768 62 j3_1536 j0_2304
private theorem j5_0 : span current 0 2366=true := append _ 0 1536 830 j4_0 j4_1536
theorem certified : span current 0 2366=true := j5_0
#print axioms certified
end PrimeChecks
