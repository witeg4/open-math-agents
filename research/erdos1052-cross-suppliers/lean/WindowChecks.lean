import FermatWindow
import Span
namespace WindowChecks
open TwoCoreSpan
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private theorem part0 : span TwoCoreFermatWindow.clears 0 768=true := by decide +kernel
private theorem part768 : span TwoCoreFermatWindow.clears 768 768=true := by decide +kernel
private theorem part1536 : span TwoCoreFermatWindow.clears 1536 768=true := by decide +kernel
private theorem part2304 : span TwoCoreFermatWindow.clears 2304 768=true := by decide +kernel
private theorem part3072 : span TwoCoreFermatWindow.clears 3072 768=true := by decide +kernel
private theorem part3840 : span TwoCoreFermatWindow.clears 3840 768=true := by decide +kernel
private theorem part4608 : span TwoCoreFermatWindow.clears 4608 768=true := by decide +kernel
private theorem part5376 : span TwoCoreFermatWindow.clears 5376 768=true := by decide +kernel
private theorem part6144 : span TwoCoreFermatWindow.clears 6144 768=true := by decide +kernel
private theorem part6912 : span TwoCoreFermatWindow.clears 6912 768=true := by decide +kernel
private theorem part7680 : span TwoCoreFermatWindow.clears 7680 768=true := by decide +kernel
private theorem part8448 : span TwoCoreFermatWindow.clears 8448 768=true := by decide +kernel
private theorem part9216 : span TwoCoreFermatWindow.clears 9216 768=true := by decide +kernel
private theorem part9984 : span TwoCoreFermatWindow.clears 9984 768=true := by decide +kernel
private theorem part10752 : span TwoCoreFermatWindow.clears 10752 768=true := by decide +kernel
private theorem part11520 : span TwoCoreFermatWindow.clears 11520 768=true := by decide +kernel
private theorem part12288 : span TwoCoreFermatWindow.clears 12288 768=true := by decide +kernel
private theorem part13056 : span TwoCoreFermatWindow.clears 13056 768=true := by decide +kernel
private theorem part13824 : span TwoCoreFermatWindow.clears 13824 768=true := by decide +kernel
private theorem part14592 : span TwoCoreFermatWindow.clears 14592 768=true := by decide +kernel
private theorem part15360 : span TwoCoreFermatWindow.clears 15360 768=true := by decide +kernel
private theorem part16128 : span TwoCoreFermatWindow.clears 16128 768=true := by decide +kernel
private theorem part16896 : span TwoCoreFermatWindow.clears 16896 768=true := by decide +kernel
private theorem part17664 : span TwoCoreFermatWindow.clears 17664 768=true := by decide +kernel
private theorem part18432 : span TwoCoreFermatWindow.clears 18432 768=true := by decide +kernel
private theorem part19200 : span TwoCoreFermatWindow.clears 19200 768=true := by decide +kernel
private theorem part19968 : span TwoCoreFermatWindow.clears 19968 768=true := by decide +kernel
private theorem part20736 : span TwoCoreFermatWindow.clears 20736 768=true := by decide +kernel
private theorem part21504 : span TwoCoreFermatWindow.clears 21504 768=true := by decide +kernel
private theorem part22272 : span TwoCoreFermatWindow.clears 22272 768=true := by decide +kernel
private theorem part23040 : span TwoCoreFermatWindow.clears 23040 768=true := by decide +kernel
private theorem part23808 : span TwoCoreFermatWindow.clears 23808 768=true := by decide +kernel
private theorem part24576 : span TwoCoreFermatWindow.clears 24576 768=true := by decide +kernel
private theorem part25344 : span TwoCoreFermatWindow.clears 25344 768=true := by decide +kernel
private theorem part26112 : span TwoCoreFermatWindow.clears 26112 768=true := by decide +kernel
private theorem part26880 : span TwoCoreFermatWindow.clears 26880 768=true := by decide +kernel
private theorem part27648 : span TwoCoreFermatWindow.clears 27648 768=true := by decide +kernel
private theorem part28416 : span TwoCoreFermatWindow.clears 28416 768=true := by decide +kernel
private theorem part29184 : span TwoCoreFermatWindow.clears 29184 768=true := by decide +kernel
private theorem part29952 : span TwoCoreFermatWindow.clears 29952 768=true := by decide +kernel
private theorem part30720 : span TwoCoreFermatWindow.clears 30720 768=true := by decide +kernel
private theorem part31488 : span TwoCoreFermatWindow.clears 31488 768=true := by decide +kernel
private theorem part32256 : span TwoCoreFermatWindow.clears 32256 768=true := by decide +kernel
private theorem part33024 : span TwoCoreFermatWindow.clears 33024 768=true := by decide +kernel
private theorem part33792 : span TwoCoreFermatWindow.clears 33792 768=true := by decide +kernel
private theorem part34560 : span TwoCoreFermatWindow.clears 34560 768=true := by decide +kernel
private theorem part35328 : span TwoCoreFermatWindow.clears 35328 768=true := by decide +kernel
private theorem part36096 : span TwoCoreFermatWindow.clears 36096 768=true := by decide +kernel
private theorem part36864 : span TwoCoreFermatWindow.clears 36864 768=true := by decide +kernel
private theorem part37632 : span TwoCoreFermatWindow.clears 37632 768=true := by decide +kernel
private theorem part38400 : span TwoCoreFermatWindow.clears 38400 768=true := by decide +kernel
private theorem part39168 : span TwoCoreFermatWindow.clears 39168 768=true := by decide +kernel
private theorem part39936 : span TwoCoreFermatWindow.clears 39936 768=true := by decide +kernel
private theorem part40704 : span TwoCoreFermatWindow.clears 40704 768=true := by decide +kernel
private theorem part41472 : span TwoCoreFermatWindow.clears 41472 768=true := by decide +kernel
private theorem part42240 : span TwoCoreFermatWindow.clears 42240 768=true := by decide +kernel
private theorem part43008 : span TwoCoreFermatWindow.clears 43008 768=true := by decide +kernel
private theorem part43776 : span TwoCoreFermatWindow.clears 43776 768=true := by decide +kernel
private theorem part44544 : span TwoCoreFermatWindow.clears 44544 768=true := by decide +kernel
private theorem part45312 : span TwoCoreFermatWindow.clears 45312 768=true := by decide +kernel
private theorem part46080 : span TwoCoreFermatWindow.clears 46080 768=true := by decide +kernel
private theorem part46848 : span TwoCoreFermatWindow.clears 46848 768=true := by decide +kernel
private theorem part47616 : span TwoCoreFermatWindow.clears 47616 768=true := by decide +kernel
private theorem part48384 : span TwoCoreFermatWindow.clears 48384 768=true := by decide +kernel
private theorem part49152 : span TwoCoreFermatWindow.clears 49152 768=true := by decide +kernel
private theorem part49920 : span TwoCoreFermatWindow.clears 49920 768=true := by decide +kernel
private theorem part50688 : span TwoCoreFermatWindow.clears 50688 768=true := by decide +kernel
private theorem part51456 : span TwoCoreFermatWindow.clears 51456 768=true := by decide +kernel
private theorem part52224 : span TwoCoreFermatWindow.clears 52224 768=true := by decide +kernel
private theorem part52992 : span TwoCoreFermatWindow.clears 52992 768=true := by decide +kernel
private theorem part53760 : span TwoCoreFermatWindow.clears 53760 768=true := by decide +kernel
private theorem part54528 : span TwoCoreFermatWindow.clears 54528 768=true := by decide +kernel
private theorem part55296 : span TwoCoreFermatWindow.clears 55296 768=true := by decide +kernel
private theorem part56064 : span TwoCoreFermatWindow.clears 56064 768=true := by decide +kernel
private theorem part56832 : span TwoCoreFermatWindow.clears 56832 768=true := by decide +kernel
private theorem part57600 : span TwoCoreFermatWindow.clears 57600 768=true := by decide +kernel
private theorem part58368 : span TwoCoreFermatWindow.clears 58368 768=true := by decide +kernel
private theorem part59136 : span TwoCoreFermatWindow.clears 59136 768=true := by decide +kernel
private theorem part59904 : span TwoCoreFermatWindow.clears 59904 768=true := by decide +kernel
private theorem part60672 : span TwoCoreFermatWindow.clears 60672 768=true := by decide +kernel
private theorem part61440 : span TwoCoreFermatWindow.clears 61440 768=true := by decide +kernel
private theorem part62208 : span TwoCoreFermatWindow.clears 62208 768=true := by decide +kernel
private theorem part62976 : span TwoCoreFermatWindow.clears 62976 768=true := by decide +kernel
private theorem part63744 : span TwoCoreFermatWindow.clears 63744 768=true := by decide +kernel
private theorem part64512 : span TwoCoreFermatWindow.clears 64512 768=true := by decide +kernel
private theorem part65280 : span TwoCoreFermatWindow.clears 65280 768=true := by decide +kernel
private theorem part66048 : span TwoCoreFermatWindow.clears 66048 768=true := by decide +kernel
private theorem part66816 : span TwoCoreFermatWindow.clears 66816 768=true := by decide +kernel
private theorem part67584 : span TwoCoreFermatWindow.clears 67584 768=true := by decide +kernel
private theorem part68352 : span TwoCoreFermatWindow.clears 68352 768=true := by decide +kernel
private theorem part69120 : span TwoCoreFermatWindow.clears 69120 768=true := by decide +kernel
private theorem part69888 : span TwoCoreFermatWindow.clears 69888 768=true := by decide +kernel
private theorem part70656 : span TwoCoreFermatWindow.clears 70656 768=true := by decide +kernel
private theorem part71424 : span TwoCoreFermatWindow.clears 71424 768=true := by decide +kernel
private theorem part72192 : span TwoCoreFermatWindow.clears 72192 768=true := by decide +kernel
private theorem part72960 : span TwoCoreFermatWindow.clears 72960 768=true := by decide +kernel
private theorem part73728 : span TwoCoreFermatWindow.clears 73728 768=true := by decide +kernel
private theorem part74496 : span TwoCoreFermatWindow.clears 74496 768=true := by decide +kernel
private theorem part75264 : span TwoCoreFermatWindow.clears 75264 768=true := by decide +kernel
private theorem part76032 : span TwoCoreFermatWindow.clears 76032 768=true := by decide +kernel
private theorem part76800 : span TwoCoreFermatWindow.clears 76800 768=true := by decide +kernel
private theorem part77568 : span TwoCoreFermatWindow.clears 77568 768=true := by decide +kernel
private theorem part78336 : span TwoCoreFermatWindow.clears 78336 768=true := by decide +kernel
private theorem part79104 : span TwoCoreFermatWindow.clears 79104 768=true := by decide +kernel
private theorem part79872 : span TwoCoreFermatWindow.clears 79872 768=true := by decide +kernel
private theorem part80640 : span TwoCoreFermatWindow.clears 80640 768=true := by decide +kernel
private theorem part81408 : span TwoCoreFermatWindow.clears 81408 768=true := by decide +kernel
private theorem part82176 : span TwoCoreFermatWindow.clears 82176 768=true := by decide +kernel
private theorem part82944 : span TwoCoreFermatWindow.clears 82944 768=true := by decide +kernel
private theorem part83712 : span TwoCoreFermatWindow.clears 83712 768=true := by decide +kernel
private theorem part84480 : span TwoCoreFermatWindow.clears 84480 768=true := by decide +kernel
private theorem part85248 : span TwoCoreFermatWindow.clears 85248 768=true := by decide +kernel
private theorem part86016 : span TwoCoreFermatWindow.clears 86016 768=true := by decide +kernel
private theorem part86784 : span TwoCoreFermatWindow.clears 86784 768=true := by decide +kernel
private theorem part87552 : span TwoCoreFermatWindow.clears 87552 768=true := by decide +kernel
private theorem part88320 : span TwoCoreFermatWindow.clears 88320 768=true := by decide +kernel
private theorem part89088 : span TwoCoreFermatWindow.clears 89088 768=true := by decide +kernel
private theorem part89856 : span TwoCoreFermatWindow.clears 89856 768=true := by decide +kernel
private theorem part90624 : span TwoCoreFermatWindow.clears 90624 768=true := by decide +kernel
private theorem part91392 : span TwoCoreFermatWindow.clears 91392 768=true := by decide +kernel
private theorem part92160 : span TwoCoreFermatWindow.clears 92160 768=true := by decide +kernel
private theorem part92928 : span TwoCoreFermatWindow.clears 92928 768=true := by decide +kernel
private theorem part93696 : span TwoCoreFermatWindow.clears 93696 768=true := by decide +kernel
private theorem part94464 : span TwoCoreFermatWindow.clears 94464 768=true := by decide +kernel
private theorem part95232 : span TwoCoreFermatWindow.clears 95232 768=true := by decide +kernel
private theorem part96000 : span TwoCoreFermatWindow.clears 96000 768=true := by decide +kernel
private theorem part96768 : span TwoCoreFermatWindow.clears 96768 768=true := by decide +kernel
private theorem part97536 : span TwoCoreFermatWindow.clears 97536 768=true := by decide +kernel
private theorem part98304 : span TwoCoreFermatWindow.clears 98304 768=true := by decide +kernel
private theorem part99072 : span TwoCoreFermatWindow.clears 99072 768=true := by decide +kernel
private theorem part99840 : span TwoCoreFermatWindow.clears 99840 768=true := by decide +kernel
private theorem part100608 : span TwoCoreFermatWindow.clears 100608 768=true := by decide +kernel
private theorem part101376 : span TwoCoreFermatWindow.clears 101376 768=true := by decide +kernel
private theorem part102144 : span TwoCoreFermatWindow.clears 102144 768=true := by decide +kernel
private theorem part102912 : span TwoCoreFermatWindow.clears 102912 768=true := by decide +kernel
private theorem part103680 : span TwoCoreFermatWindow.clears 103680 768=true := by decide +kernel
private theorem part104448 : span TwoCoreFermatWindow.clears 104448 768=true := by decide +kernel
private theorem part105216 : span TwoCoreFermatWindow.clears 105216 768=true := by decide +kernel
private theorem part105984 : span TwoCoreFermatWindow.clears 105984 768=true := by decide +kernel
private theorem part106752 : span TwoCoreFermatWindow.clears 106752 768=true := by decide +kernel
private theorem part107520 : span TwoCoreFermatWindow.clears 107520 768=true := by decide +kernel
private theorem part108288 : span TwoCoreFermatWindow.clears 108288 768=true := by decide +kernel
private theorem part109056 : span TwoCoreFermatWindow.clears 109056 768=true := by decide +kernel
private theorem part109824 : span TwoCoreFermatWindow.clears 109824 768=true := by decide +kernel
private theorem part110592 : span TwoCoreFermatWindow.clears 110592 768=true := by decide +kernel
private theorem part111360 : span TwoCoreFermatWindow.clears 111360 768=true := by decide +kernel
private theorem part112128 : span TwoCoreFermatWindow.clears 112128 768=true := by decide +kernel
private theorem part112896 : span TwoCoreFermatWindow.clears 112896 768=true := by decide +kernel
private theorem part113664 : span TwoCoreFermatWindow.clears 113664 768=true := by decide +kernel
private theorem part114432 : span TwoCoreFermatWindow.clears 114432 768=true := by decide +kernel
private theorem part115200 : span TwoCoreFermatWindow.clears 115200 768=true := by decide +kernel
private theorem part115968 : span TwoCoreFermatWindow.clears 115968 768=true := by decide +kernel
private theorem part116736 : span TwoCoreFermatWindow.clears 116736 768=true := by decide +kernel
private theorem part117504 : span TwoCoreFermatWindow.clears 117504 768=true := by decide +kernel
private theorem part118272 : span TwoCoreFermatWindow.clears 118272 768=true := by decide +kernel
private theorem part119040 : span TwoCoreFermatWindow.clears 119040 768=true := by decide +kernel
private theorem part119808 : span TwoCoreFermatWindow.clears 119808 768=true := by decide +kernel
private theorem part120576 : span TwoCoreFermatWindow.clears 120576 768=true := by decide +kernel
private theorem part121344 : span TwoCoreFermatWindow.clears 121344 768=true := by decide +kernel
private theorem part122112 : span TwoCoreFermatWindow.clears 122112 768=true := by decide +kernel
private theorem part122880 : span TwoCoreFermatWindow.clears 122880 768=true := by decide +kernel
private theorem part123648 : span TwoCoreFermatWindow.clears 123648 768=true := by decide +kernel
private theorem part124416 : span TwoCoreFermatWindow.clears 124416 768=true := by decide +kernel
private theorem part125184 : span TwoCoreFermatWindow.clears 125184 768=true := by decide +kernel
private theorem part125952 : span TwoCoreFermatWindow.clears 125952 768=true := by decide +kernel
private theorem part126720 : span TwoCoreFermatWindow.clears 126720 768=true := by decide +kernel
private theorem part127488 : span TwoCoreFermatWindow.clears 127488 768=true := by decide +kernel
private theorem part128256 : span TwoCoreFermatWindow.clears 128256 768=true := by decide +kernel
private theorem part129024 : span TwoCoreFermatWindow.clears 129024 768=true := by decide +kernel
private theorem part129792 : span TwoCoreFermatWindow.clears 129792 768=true := by decide +kernel
private theorem part130560 : span TwoCoreFermatWindow.clears 130560 768=true := by decide +kernel
private theorem part131328 : span TwoCoreFermatWindow.clears 131328 768=true := by decide +kernel
private theorem part132096 : span TwoCoreFermatWindow.clears 132096 768=true := by decide +kernel
private theorem part132864 : span TwoCoreFermatWindow.clears 132864 768=true := by decide +kernel
private theorem part133632 : span TwoCoreFermatWindow.clears 133632 768=true := by decide +kernel
private theorem part134400 : span TwoCoreFermatWindow.clears 134400 768=true := by decide +kernel
private theorem part135168 : span TwoCoreFermatWindow.clears 135168 768=true := by decide +kernel
private theorem part135936 : span TwoCoreFermatWindow.clears 135936 768=true := by decide +kernel
private theorem part136704 : span TwoCoreFermatWindow.clears 136704 768=true := by decide +kernel
private theorem part137472 : span TwoCoreFermatWindow.clears 137472 768=true := by decide +kernel
private theorem part138240 : span TwoCoreFermatWindow.clears 138240 768=true := by decide +kernel
private theorem part139008 : span TwoCoreFermatWindow.clears 139008 768=true := by decide +kernel
private theorem part139776 : span TwoCoreFermatWindow.clears 139776 768=true := by decide +kernel
private theorem part140544 : span TwoCoreFermatWindow.clears 140544 768=true := by decide +kernel
private theorem part141312 : span TwoCoreFermatWindow.clears 141312 768=true := by decide +kernel
private theorem part142080 : span TwoCoreFermatWindow.clears 142080 768=true := by decide +kernel
private theorem part142848 : span TwoCoreFermatWindow.clears 142848 768=true := by decide +kernel
private theorem part143616 : span TwoCoreFermatWindow.clears 143616 768=true := by decide +kernel
private theorem part144384 : span TwoCoreFermatWindow.clears 144384 768=true := by decide +kernel
private theorem part145152 : span TwoCoreFermatWindow.clears 145152 768=true := by decide +kernel
private theorem part145920 : span TwoCoreFermatWindow.clears 145920 768=true := by decide +kernel
private theorem part146688 : span TwoCoreFermatWindow.clears 146688 768=true := by decide +kernel
private theorem part147456 : span TwoCoreFermatWindow.clears 147456 768=true := by decide +kernel
private theorem part148224 : span TwoCoreFermatWindow.clears 148224 768=true := by decide +kernel
private theorem part148992 : span TwoCoreFermatWindow.clears 148992 768=true := by decide +kernel
private theorem part149760 : span TwoCoreFermatWindow.clears 149760 768=true := by decide +kernel
private theorem part150528 : span TwoCoreFermatWindow.clears 150528 768=true := by decide +kernel
private theorem part151296 : span TwoCoreFermatWindow.clears 151296 768=true := by decide +kernel
private theorem part152064 : span TwoCoreFermatWindow.clears 152064 768=true := by decide +kernel
private theorem part152832 : span TwoCoreFermatWindow.clears 152832 768=true := by decide +kernel
private theorem part153600 : span TwoCoreFermatWindow.clears 153600 768=true := by decide +kernel
private theorem part154368 : span TwoCoreFermatWindow.clears 154368 768=true := by decide +kernel
private theorem part155136 : span TwoCoreFermatWindow.clears 155136 768=true := by decide +kernel
private theorem part155904 : span TwoCoreFermatWindow.clears 155904 768=true := by decide +kernel
private theorem part156672 : span TwoCoreFermatWindow.clears 156672 768=true := by decide +kernel
private theorem part157440 : span TwoCoreFermatWindow.clears 157440 768=true := by decide +kernel
private theorem part158208 : span TwoCoreFermatWindow.clears 158208 768=true := by decide +kernel
private theorem part158976 : span TwoCoreFermatWindow.clears 158976 768=true := by decide +kernel
private theorem part159744 : span TwoCoreFermatWindow.clears 159744 768=true := by decide +kernel
private theorem part160512 : span TwoCoreFermatWindow.clears 160512 768=true := by decide +kernel
private theorem part161280 : span TwoCoreFermatWindow.clears 161280 768=true := by decide +kernel
private theorem part162048 : span TwoCoreFermatWindow.clears 162048 768=true := by decide +kernel
private theorem part162816 : span TwoCoreFermatWindow.clears 162816 768=true := by decide +kernel
private theorem part163584 : span TwoCoreFermatWindow.clears 163584 768=true := by decide +kernel
private theorem part164352 : span TwoCoreFermatWindow.clears 164352 768=true := by decide +kernel
private theorem part165120 : span TwoCoreFermatWindow.clears 165120 768=true := by decide +kernel
private theorem part165888 : span TwoCoreFermatWindow.clears 165888 768=true := by decide +kernel
private theorem part166656 : span TwoCoreFermatWindow.clears 166656 768=true := by decide +kernel
private theorem part167424 : span TwoCoreFermatWindow.clears 167424 768=true := by decide +kernel
private theorem part168192 : span TwoCoreFermatWindow.clears 168192 768=true := by decide +kernel
private theorem part168960 : span TwoCoreFermatWindow.clears 168960 768=true := by decide +kernel
private theorem part169728 : span TwoCoreFermatWindow.clears 169728 768=true := by decide +kernel
private theorem part170496 : span TwoCoreFermatWindow.clears 170496 768=true := by decide +kernel
private theorem part171264 : span TwoCoreFermatWindow.clears 171264 768=true := by decide +kernel
private theorem part172032 : span TwoCoreFermatWindow.clears 172032 768=true := by decide +kernel
private theorem part172800 : span TwoCoreFermatWindow.clears 172800 768=true := by decide +kernel
private theorem part173568 : span TwoCoreFermatWindow.clears 173568 768=true := by decide +kernel
private theorem part174336 : span TwoCoreFermatWindow.clears 174336 768=true := by decide +kernel
private theorem part175104 : span TwoCoreFermatWindow.clears 175104 768=true := by decide +kernel
private theorem part175872 : span TwoCoreFermatWindow.clears 175872 768=true := by decide +kernel
private theorem part176640 : span TwoCoreFermatWindow.clears 176640 768=true := by decide +kernel
private theorem part177408 : span TwoCoreFermatWindow.clears 177408 768=true := by decide +kernel
private theorem part178176 : span TwoCoreFermatWindow.clears 178176 768=true := by decide +kernel
private theorem part178944 : span TwoCoreFermatWindow.clears 178944 768=true := by decide +kernel
private theorem part179712 : span TwoCoreFermatWindow.clears 179712 768=true := by decide +kernel
private theorem part180480 : span TwoCoreFermatWindow.clears 180480 768=true := by decide +kernel
private theorem part181248 : span TwoCoreFermatWindow.clears 181248 768=true := by decide +kernel
private theorem part182016 : span TwoCoreFermatWindow.clears 182016 768=true := by decide +kernel
private theorem part182784 : span TwoCoreFermatWindow.clears 182784 768=true := by decide +kernel
private theorem part183552 : span TwoCoreFermatWindow.clears 183552 768=true := by decide +kernel
private theorem part184320 : span TwoCoreFermatWindow.clears 184320 768=true := by decide +kernel
private theorem part185088 : span TwoCoreFermatWindow.clears 185088 768=true := by decide +kernel
private theorem part185856 : span TwoCoreFermatWindow.clears 185856 768=true := by decide +kernel
private theorem part186624 : span TwoCoreFermatWindow.clears 186624 768=true := by decide +kernel
private theorem part187392 : span TwoCoreFermatWindow.clears 187392 768=true := by decide +kernel
private theorem part188160 : span TwoCoreFermatWindow.clears 188160 768=true := by decide +kernel
private theorem part188928 : span TwoCoreFermatWindow.clears 188928 768=true := by decide +kernel
private theorem part189696 : span TwoCoreFermatWindow.clears 189696 768=true := by decide +kernel
private theorem part190464 : span TwoCoreFermatWindow.clears 190464 768=true := by decide +kernel
private theorem part191232 : span TwoCoreFermatWindow.clears 191232 768=true := by decide +kernel
private theorem part192000 : span TwoCoreFermatWindow.clears 192000 768=true := by decide +kernel
private theorem part192768 : span TwoCoreFermatWindow.clears 192768 768=true := by decide +kernel
private theorem part193536 : span TwoCoreFermatWindow.clears 193536 768=true := by decide +kernel
private theorem part194304 : span TwoCoreFermatWindow.clears 194304 768=true := by decide +kernel
private theorem part195072 : span TwoCoreFermatWindow.clears 195072 768=true := by decide +kernel
private theorem part195840 : span TwoCoreFermatWindow.clears 195840 768=true := by decide +kernel
private theorem part196608 : span TwoCoreFermatWindow.clears 196608 768=true := by decide +kernel
private theorem part197376 : span TwoCoreFermatWindow.clears 197376 768=true := by decide +kernel
private theorem part198144 : span TwoCoreFermatWindow.clears 198144 768=true := by decide +kernel
private theorem part198912 : span TwoCoreFermatWindow.clears 198912 768=true := by decide +kernel
private theorem part199680 : span TwoCoreFermatWindow.clears 199680 768=true := by decide +kernel
private theorem part200448 : span TwoCoreFermatWindow.clears 200448 768=true := by decide +kernel
private theorem part201216 : span TwoCoreFermatWindow.clears 201216 768=true := by decide +kernel
private theorem part201984 : span TwoCoreFermatWindow.clears 201984 768=true := by decide +kernel
private theorem part202752 : span TwoCoreFermatWindow.clears 202752 768=true := by decide +kernel
private theorem part203520 : span TwoCoreFermatWindow.clears 203520 768=true := by decide +kernel
private theorem part204288 : span TwoCoreFermatWindow.clears 204288 768=true := by decide +kernel
private theorem part205056 : span TwoCoreFermatWindow.clears 205056 768=true := by decide +kernel
private theorem part205824 : span TwoCoreFermatWindow.clears 205824 768=true := by decide +kernel
private theorem part206592 : span TwoCoreFermatWindow.clears 206592 768=true := by decide +kernel
private theorem part207360 : span TwoCoreFermatWindow.clears 207360 768=true := by decide +kernel
private theorem part208128 : span TwoCoreFermatWindow.clears 208128 768=true := by decide +kernel
private theorem part208896 : span TwoCoreFermatWindow.clears 208896 768=true := by decide +kernel
private theorem part209664 : span TwoCoreFermatWindow.clears 209664 768=true := by decide +kernel
private theorem part210432 : span TwoCoreFermatWindow.clears 210432 768=true := by decide +kernel
private theorem part211200 : span TwoCoreFermatWindow.clears 211200 768=true := by decide +kernel
private theorem part211968 : span TwoCoreFermatWindow.clears 211968 768=true := by decide +kernel
private theorem part212736 : span TwoCoreFermatWindow.clears 212736 768=true := by decide +kernel
private theorem part213504 : span TwoCoreFermatWindow.clears 213504 768=true := by decide +kernel
private theorem part214272 : span TwoCoreFermatWindow.clears 214272 768=true := by decide +kernel
private theorem part215040 : span TwoCoreFermatWindow.clears 215040 768=true := by decide +kernel
private theorem part215808 : span TwoCoreFermatWindow.clears 215808 768=true := by decide +kernel
private theorem part216576 : span TwoCoreFermatWindow.clears 216576 768=true := by decide +kernel
private theorem part217344 : span TwoCoreFermatWindow.clears 217344 768=true := by decide +kernel
private theorem part218112 : span TwoCoreFermatWindow.clears 218112 768=true := by decide +kernel
private theorem part218880 : span TwoCoreFermatWindow.clears 218880 768=true := by decide +kernel
private theorem part219648 : span TwoCoreFermatWindow.clears 219648 768=true := by decide +kernel
private theorem part220416 : span TwoCoreFermatWindow.clears 220416 768=true := by decide +kernel
private theorem part221184 : span TwoCoreFermatWindow.clears 221184 768=true := by decide +kernel
private theorem part221952 : span TwoCoreFermatWindow.clears 221952 768=true := by decide +kernel
private theorem part222720 : span TwoCoreFermatWindow.clears 222720 768=true := by decide +kernel
private theorem part223488 : span TwoCoreFermatWindow.clears 223488 768=true := by decide +kernel
private theorem part224256 : span TwoCoreFermatWindow.clears 224256 768=true := by decide +kernel
private theorem part225024 : span TwoCoreFermatWindow.clears 225024 768=true := by decide +kernel
private theorem part225792 : span TwoCoreFermatWindow.clears 225792 768=true := by decide +kernel
private theorem part226560 : span TwoCoreFermatWindow.clears 226560 768=true := by decide +kernel
private theorem part227328 : span TwoCoreFermatWindow.clears 227328 768=true := by decide +kernel
private theorem part228096 : span TwoCoreFermatWindow.clears 228096 768=true := by decide +kernel
private theorem part228864 : span TwoCoreFermatWindow.clears 228864 768=true := by decide +kernel
private theorem part229632 : span TwoCoreFermatWindow.clears 229632 768=true := by decide +kernel
private theorem part230400 : span TwoCoreFermatWindow.clears 230400 768=true := by decide +kernel
private theorem part231168 : span TwoCoreFermatWindow.clears 231168 768=true := by decide +kernel
private theorem part231936 : span TwoCoreFermatWindow.clears 231936 768=true := by decide +kernel
private theorem part232704 : span TwoCoreFermatWindow.clears 232704 768=true := by decide +kernel
private theorem part233472 : span TwoCoreFermatWindow.clears 233472 768=true := by decide +kernel
private theorem part234240 : span TwoCoreFermatWindow.clears 234240 768=true := by decide +kernel
private theorem part235008 : span TwoCoreFermatWindow.clears 235008 768=true := by decide +kernel
private theorem part235776 : span TwoCoreFermatWindow.clears 235776 768=true := by decide +kernel
private theorem part236544 : span TwoCoreFermatWindow.clears 236544 768=true := by decide +kernel
private theorem part237312 : span TwoCoreFermatWindow.clears 237312 768=true := by decide +kernel
private theorem part238080 : span TwoCoreFermatWindow.clears 238080 768=true := by decide +kernel
private theorem part238848 : span TwoCoreFermatWindow.clears 238848 768=true := by decide +kernel
private theorem part239616 : span TwoCoreFermatWindow.clears 239616 768=true := by decide +kernel
private theorem part240384 : span TwoCoreFermatWindow.clears 240384 768=true := by decide +kernel
private theorem part241152 : span TwoCoreFermatWindow.clears 241152 768=true := by decide +kernel
private theorem part241920 : span TwoCoreFermatWindow.clears 241920 768=true := by decide +kernel
private theorem part242688 : span TwoCoreFermatWindow.clears 242688 768=true := by decide +kernel
private theorem part243456 : span TwoCoreFermatWindow.clears 243456 768=true := by decide +kernel
private theorem part244224 : span TwoCoreFermatWindow.clears 244224 768=true := by decide +kernel
private theorem part244992 : span TwoCoreFermatWindow.clears 244992 768=true := by decide +kernel
private theorem part245760 : span TwoCoreFermatWindow.clears 245760 768=true := by decide +kernel
private theorem part246528 : span TwoCoreFermatWindow.clears 246528 768=true := by decide +kernel
private theorem part247296 : span TwoCoreFermatWindow.clears 247296 768=true := by decide +kernel
private theorem part248064 : span TwoCoreFermatWindow.clears 248064 768=true := by decide +kernel
private theorem part248832 : span TwoCoreFermatWindow.clears 248832 768=true := by decide +kernel
private theorem part249600 : span TwoCoreFermatWindow.clears 249600 768=true := by decide +kernel
private theorem part250368 : span TwoCoreFermatWindow.clears 250368 768=true := by decide +kernel
private theorem part251136 : span TwoCoreFermatWindow.clears 251136 768=true := by decide +kernel
private theorem part251904 : span TwoCoreFermatWindow.clears 251904 768=true := by decide +kernel
private theorem part252672 : span TwoCoreFermatWindow.clears 252672 768=true := by decide +kernel
private theorem part253440 : span TwoCoreFermatWindow.clears 253440 768=true := by decide +kernel
private theorem part254208 : span TwoCoreFermatWindow.clears 254208 768=true := by decide +kernel
private theorem part254976 : span TwoCoreFermatWindow.clears 254976 768=true := by decide +kernel
private theorem part255744 : span TwoCoreFermatWindow.clears 255744 768=true := by decide +kernel
private theorem part256512 : span TwoCoreFermatWindow.clears 256512 768=true := by decide +kernel
private theorem part257280 : span TwoCoreFermatWindow.clears 257280 768=true := by decide +kernel
private theorem part258048 : span TwoCoreFermatWindow.clears 258048 768=true := by decide +kernel
private theorem part258816 : span TwoCoreFermatWindow.clears 258816 768=true := by decide +kernel
private theorem part259584 : span TwoCoreFermatWindow.clears 259584 768=true := by decide +kernel
private theorem part260352 : span TwoCoreFermatWindow.clears 260352 768=true := by decide +kernel
private theorem part261120 : span TwoCoreFermatWindow.clears 261120 768=true := by decide +kernel
private theorem part261888 : span TwoCoreFermatWindow.clears 261888 768=true := by decide +kernel
private theorem part262656 : span TwoCoreFermatWindow.clears 262656 768=true := by decide +kernel
private theorem part263424 : span TwoCoreFermatWindow.clears 263424 768=true := by decide +kernel
private theorem part264192 : span TwoCoreFermatWindow.clears 264192 768=true := by decide +kernel
private theorem part264960 : span TwoCoreFermatWindow.clears 264960 768=true := by decide +kernel
private theorem part265728 : span TwoCoreFermatWindow.clears 265728 768=true := by decide +kernel
private theorem part266496 : span TwoCoreFermatWindow.clears 266496 768=true := by decide +kernel
private theorem part267264 : span TwoCoreFermatWindow.clears 267264 768=true := by decide +kernel
private theorem part268032 : span TwoCoreFermatWindow.clears 268032 768=true := by decide +kernel
private theorem part268800 : span TwoCoreFermatWindow.clears 268800 768=true := by decide +kernel
private theorem part269568 : span TwoCoreFermatWindow.clears 269568 768=true := by decide +kernel
private theorem part270336 : span TwoCoreFermatWindow.clears 270336 768=true := by decide +kernel
private theorem part271104 : span TwoCoreFermatWindow.clears 271104 768=true := by decide +kernel
private theorem part271872 : span TwoCoreFermatWindow.clears 271872 768=true := by decide +kernel
private theorem part272640 : span TwoCoreFermatWindow.clears 272640 768=true := by decide +kernel
private theorem part273408 : span TwoCoreFermatWindow.clears 273408 768=true := by decide +kernel
private theorem part274176 : span TwoCoreFermatWindow.clears 274176 768=true := by decide +kernel
private theorem part274944 : span TwoCoreFermatWindow.clears 274944 768=true := by decide +kernel
private theorem part275712 : span TwoCoreFermatWindow.clears 275712 768=true := by decide +kernel
private theorem part276480 : span TwoCoreFermatWindow.clears 276480 768=true := by decide +kernel
private theorem part277248 : span TwoCoreFermatWindow.clears 277248 768=true := by decide +kernel
private theorem part278016 : span TwoCoreFermatWindow.clears 278016 768=true := by decide +kernel
private theorem part278784 : span TwoCoreFermatWindow.clears 278784 768=true := by decide +kernel
private theorem part279552 : span TwoCoreFermatWindow.clears 279552 768=true := by decide +kernel
private theorem part280320 : span TwoCoreFermatWindow.clears 280320 768=true := by decide +kernel
private theorem part281088 : span TwoCoreFermatWindow.clears 281088 768=true := by decide +kernel
private theorem part281856 : span TwoCoreFermatWindow.clears 281856 768=true := by decide +kernel
private theorem part282624 : span TwoCoreFermatWindow.clears 282624 768=true := by decide +kernel
private theorem part283392 : span TwoCoreFermatWindow.clears 283392 768=true := by decide +kernel
private theorem part284160 : span TwoCoreFermatWindow.clears 284160 768=true := by decide +kernel
private theorem part284928 : span TwoCoreFermatWindow.clears 284928 768=true := by decide +kernel
private theorem part285696 : span TwoCoreFermatWindow.clears 285696 768=true := by decide +kernel
private theorem part286464 : span TwoCoreFermatWindow.clears 286464 768=true := by decide +kernel
private theorem part287232 : span TwoCoreFermatWindow.clears 287232 768=true := by decide +kernel
private theorem part288000 : span TwoCoreFermatWindow.clears 288000 768=true := by decide +kernel
private theorem part288768 : span TwoCoreFermatWindow.clears 288768 768=true := by decide +kernel
private theorem part289536 : span TwoCoreFermatWindow.clears 289536 768=true := by decide +kernel
private theorem part290304 : span TwoCoreFermatWindow.clears 290304 768=true := by decide +kernel
private theorem part291072 : span TwoCoreFermatWindow.clears 291072 768=true := by decide +kernel
private theorem part291840 : span TwoCoreFermatWindow.clears 291840 768=true := by decide +kernel
private theorem part292608 : span TwoCoreFermatWindow.clears 292608 768=true := by decide +kernel
private theorem part293376 : span TwoCoreFermatWindow.clears 293376 768=true := by decide +kernel
private theorem part294144 : span TwoCoreFermatWindow.clears 294144 768=true := by decide +kernel
private theorem part294912 : span TwoCoreFermatWindow.clears 294912 768=true := by decide +kernel
private theorem part295680 : span TwoCoreFermatWindow.clears 295680 768=true := by decide +kernel
private theorem part296448 : span TwoCoreFermatWindow.clears 296448 768=true := by decide +kernel
private theorem part297216 : span TwoCoreFermatWindow.clears 297216 768=true := by decide +kernel
private theorem part297984 : span TwoCoreFermatWindow.clears 297984 768=true := by decide +kernel
private theorem part298752 : span TwoCoreFermatWindow.clears 298752 768=true := by decide +kernel
private theorem part299520 : span TwoCoreFermatWindow.clears 299520 768=true := by decide +kernel
private theorem part300288 : span TwoCoreFermatWindow.clears 300288 768=true := by decide +kernel
private theorem part301056 : span TwoCoreFermatWindow.clears 301056 768=true := by decide +kernel
private theorem part301824 : span TwoCoreFermatWindow.clears 301824 768=true := by decide +kernel
private theorem part302592 : span TwoCoreFermatWindow.clears 302592 768=true := by decide +kernel
private theorem part303360 : span TwoCoreFermatWindow.clears 303360 768=true := by decide +kernel
private theorem part304128 : span TwoCoreFermatWindow.clears 304128 768=true := by decide +kernel
private theorem part304896 : span TwoCoreFermatWindow.clears 304896 768=true := by decide +kernel
private theorem part305664 : span TwoCoreFermatWindow.clears 305664 768=true := by decide +kernel
private theorem part306432 : span TwoCoreFermatWindow.clears 306432 768=true := by decide +kernel
private theorem part307200 : span TwoCoreFermatWindow.clears 307200 768=true := by decide +kernel
private theorem part307968 : span TwoCoreFermatWindow.clears 307968 768=true := by decide +kernel
private theorem part308736 : span TwoCoreFermatWindow.clears 308736 768=true := by decide +kernel
private theorem part309504 : span TwoCoreFermatWindow.clears 309504 768=true := by decide +kernel
private theorem part310272 : span TwoCoreFermatWindow.clears 310272 768=true := by decide +kernel
private theorem part311040 : span TwoCoreFermatWindow.clears 311040 768=true := by decide +kernel
private theorem part311808 : span TwoCoreFermatWindow.clears 311808 768=true := by decide +kernel
private theorem part312576 : span TwoCoreFermatWindow.clears 312576 768=true := by decide +kernel
private theorem part313344 : span TwoCoreFermatWindow.clears 313344 768=true := by decide +kernel
private theorem part314112 : span TwoCoreFermatWindow.clears 314112 768=true := by decide +kernel
private theorem part314880 : span TwoCoreFermatWindow.clears 314880 768=true := by decide +kernel
private theorem part315648 : span TwoCoreFermatWindow.clears 315648 768=true := by decide +kernel
private theorem part316416 : span TwoCoreFermatWindow.clears 316416 768=true := by decide +kernel
private theorem part317184 : span TwoCoreFermatWindow.clears 317184 768=true := by decide +kernel
private theorem part317952 : span TwoCoreFermatWindow.clears 317952 768=true := by decide +kernel
private theorem part318720 : span TwoCoreFermatWindow.clears 318720 768=true := by decide +kernel
private theorem part319488 : span TwoCoreFermatWindow.clears 319488 768=true := by decide +kernel
private theorem part320256 : span TwoCoreFermatWindow.clears 320256 768=true := by decide +kernel
private theorem part321024 : span TwoCoreFermatWindow.clears 321024 768=true := by decide +kernel
private theorem part321792 : span TwoCoreFermatWindow.clears 321792 768=true := by decide +kernel
private theorem part322560 : span TwoCoreFermatWindow.clears 322560 768=true := by decide +kernel
private theorem part323328 : span TwoCoreFermatWindow.clears 323328 768=true := by decide +kernel
private theorem part324096 : span TwoCoreFermatWindow.clears 324096 768=true := by decide +kernel
private theorem part324864 : span TwoCoreFermatWindow.clears 324864 768=true := by decide +kernel
private theorem part325632 : span TwoCoreFermatWindow.clears 325632 768=true := by decide +kernel
private theorem part326400 : span TwoCoreFermatWindow.clears 326400 768=true := by decide +kernel
private theorem part327168 : span TwoCoreFermatWindow.clears 327168 768=true := by decide +kernel
private theorem part327936 : span TwoCoreFermatWindow.clears 327936 768=true := by decide +kernel
private theorem part328704 : span TwoCoreFermatWindow.clears 328704 768=true := by decide +kernel
private theorem part329472 : span TwoCoreFermatWindow.clears 329472 768=true := by decide +kernel
private theorem part330240 : span TwoCoreFermatWindow.clears 330240 768=true := by decide +kernel
private theorem part331008 : span TwoCoreFermatWindow.clears 331008 768=true := by decide +kernel
private theorem part331776 : span TwoCoreFermatWindow.clears 331776 768=true := by decide +kernel
private theorem part332544 : span TwoCoreFermatWindow.clears 332544 768=true := by decide +kernel
private theorem part333312 : span TwoCoreFermatWindow.clears 333312 768=true := by decide +kernel
private theorem part334080 : span TwoCoreFermatWindow.clears 334080 768=true := by decide +kernel
private theorem part334848 : span TwoCoreFermatWindow.clears 334848 768=true := by decide +kernel
private theorem part335616 : span TwoCoreFermatWindow.clears 335616 768=true := by decide +kernel
private theorem part336384 : span TwoCoreFermatWindow.clears 336384 768=true := by decide +kernel
private theorem part337152 : span TwoCoreFermatWindow.clears 337152 768=true := by decide +kernel
private theorem part337920 : span TwoCoreFermatWindow.clears 337920 768=true := by decide +kernel
private theorem part338688 : span TwoCoreFermatWindow.clears 338688 768=true := by decide +kernel
private theorem part339456 : span TwoCoreFermatWindow.clears 339456 768=true := by decide +kernel
private theorem part340224 : span TwoCoreFermatWindow.clears 340224 768=true := by decide +kernel
private theorem part340992 : span TwoCoreFermatWindow.clears 340992 768=true := by decide +kernel
private theorem part341760 : span TwoCoreFermatWindow.clears 341760 768=true := by decide +kernel
private theorem part342528 : span TwoCoreFermatWindow.clears 342528 768=true := by decide +kernel
private theorem part343296 : span TwoCoreFermatWindow.clears 343296 768=true := by decide +kernel
private theorem part344064 : span TwoCoreFermatWindow.clears 344064 768=true := by decide +kernel
private theorem part344832 : span TwoCoreFermatWindow.clears 344832 768=true := by decide +kernel
private theorem part345600 : span TwoCoreFermatWindow.clears 345600 768=true := by decide +kernel
private theorem part346368 : span TwoCoreFermatWindow.clears 346368 768=true := by decide +kernel
private theorem part347136 : span TwoCoreFermatWindow.clears 347136 768=true := by decide +kernel
private theorem part347904 : span TwoCoreFermatWindow.clears 347904 768=true := by decide +kernel
private theorem part348672 : span TwoCoreFermatWindow.clears 348672 768=true := by decide +kernel
private theorem part349440 : span TwoCoreFermatWindow.clears 349440 86=true := by decide +kernel
private theorem j0_0 : span TwoCoreFermatWindow.clears 0 1536=true := append _ 0 768 768 part0 part768
private theorem j0_1536 : span TwoCoreFermatWindow.clears 1536 1536=true := append _ 1536 768 768 part1536 part2304
private theorem j0_3072 : span TwoCoreFermatWindow.clears 3072 1536=true := append _ 3072 768 768 part3072 part3840
private theorem j0_4608 : span TwoCoreFermatWindow.clears 4608 1536=true := append _ 4608 768 768 part4608 part5376
private theorem j0_6144 : span TwoCoreFermatWindow.clears 6144 1536=true := append _ 6144 768 768 part6144 part6912
private theorem j0_7680 : span TwoCoreFermatWindow.clears 7680 1536=true := append _ 7680 768 768 part7680 part8448
private theorem j0_9216 : span TwoCoreFermatWindow.clears 9216 1536=true := append _ 9216 768 768 part9216 part9984
private theorem j0_10752 : span TwoCoreFermatWindow.clears 10752 1536=true := append _ 10752 768 768 part10752 part11520
private theorem j0_12288 : span TwoCoreFermatWindow.clears 12288 1536=true := append _ 12288 768 768 part12288 part13056
private theorem j0_13824 : span TwoCoreFermatWindow.clears 13824 1536=true := append _ 13824 768 768 part13824 part14592
private theorem j0_15360 : span TwoCoreFermatWindow.clears 15360 1536=true := append _ 15360 768 768 part15360 part16128
private theorem j0_16896 : span TwoCoreFermatWindow.clears 16896 1536=true := append _ 16896 768 768 part16896 part17664
private theorem j0_18432 : span TwoCoreFermatWindow.clears 18432 1536=true := append _ 18432 768 768 part18432 part19200
private theorem j0_19968 : span TwoCoreFermatWindow.clears 19968 1536=true := append _ 19968 768 768 part19968 part20736
private theorem j0_21504 : span TwoCoreFermatWindow.clears 21504 1536=true := append _ 21504 768 768 part21504 part22272
private theorem j0_23040 : span TwoCoreFermatWindow.clears 23040 1536=true := append _ 23040 768 768 part23040 part23808
private theorem j0_24576 : span TwoCoreFermatWindow.clears 24576 1536=true := append _ 24576 768 768 part24576 part25344
private theorem j0_26112 : span TwoCoreFermatWindow.clears 26112 1536=true := append _ 26112 768 768 part26112 part26880
private theorem j0_27648 : span TwoCoreFermatWindow.clears 27648 1536=true := append _ 27648 768 768 part27648 part28416
private theorem j0_29184 : span TwoCoreFermatWindow.clears 29184 1536=true := append _ 29184 768 768 part29184 part29952
private theorem j0_30720 : span TwoCoreFermatWindow.clears 30720 1536=true := append _ 30720 768 768 part30720 part31488
private theorem j0_32256 : span TwoCoreFermatWindow.clears 32256 1536=true := append _ 32256 768 768 part32256 part33024
private theorem j0_33792 : span TwoCoreFermatWindow.clears 33792 1536=true := append _ 33792 768 768 part33792 part34560
private theorem j0_35328 : span TwoCoreFermatWindow.clears 35328 1536=true := append _ 35328 768 768 part35328 part36096
private theorem j0_36864 : span TwoCoreFermatWindow.clears 36864 1536=true := append _ 36864 768 768 part36864 part37632
private theorem j0_38400 : span TwoCoreFermatWindow.clears 38400 1536=true := append _ 38400 768 768 part38400 part39168
private theorem j0_39936 : span TwoCoreFermatWindow.clears 39936 1536=true := append _ 39936 768 768 part39936 part40704
private theorem j0_41472 : span TwoCoreFermatWindow.clears 41472 1536=true := append _ 41472 768 768 part41472 part42240
private theorem j0_43008 : span TwoCoreFermatWindow.clears 43008 1536=true := append _ 43008 768 768 part43008 part43776
private theorem j0_44544 : span TwoCoreFermatWindow.clears 44544 1536=true := append _ 44544 768 768 part44544 part45312
private theorem j0_46080 : span TwoCoreFermatWindow.clears 46080 1536=true := append _ 46080 768 768 part46080 part46848
private theorem j0_47616 : span TwoCoreFermatWindow.clears 47616 1536=true := append _ 47616 768 768 part47616 part48384
private theorem j0_49152 : span TwoCoreFermatWindow.clears 49152 1536=true := append _ 49152 768 768 part49152 part49920
private theorem j0_50688 : span TwoCoreFermatWindow.clears 50688 1536=true := append _ 50688 768 768 part50688 part51456
private theorem j0_52224 : span TwoCoreFermatWindow.clears 52224 1536=true := append _ 52224 768 768 part52224 part52992
private theorem j0_53760 : span TwoCoreFermatWindow.clears 53760 1536=true := append _ 53760 768 768 part53760 part54528
private theorem j0_55296 : span TwoCoreFermatWindow.clears 55296 1536=true := append _ 55296 768 768 part55296 part56064
private theorem j0_56832 : span TwoCoreFermatWindow.clears 56832 1536=true := append _ 56832 768 768 part56832 part57600
private theorem j0_58368 : span TwoCoreFermatWindow.clears 58368 1536=true := append _ 58368 768 768 part58368 part59136
private theorem j0_59904 : span TwoCoreFermatWindow.clears 59904 1536=true := append _ 59904 768 768 part59904 part60672
private theorem j0_61440 : span TwoCoreFermatWindow.clears 61440 1536=true := append _ 61440 768 768 part61440 part62208
private theorem j0_62976 : span TwoCoreFermatWindow.clears 62976 1536=true := append _ 62976 768 768 part62976 part63744
private theorem j0_64512 : span TwoCoreFermatWindow.clears 64512 1536=true := append _ 64512 768 768 part64512 part65280
private theorem j0_66048 : span TwoCoreFermatWindow.clears 66048 1536=true := append _ 66048 768 768 part66048 part66816
private theorem j0_67584 : span TwoCoreFermatWindow.clears 67584 1536=true := append _ 67584 768 768 part67584 part68352
private theorem j0_69120 : span TwoCoreFermatWindow.clears 69120 1536=true := append _ 69120 768 768 part69120 part69888
private theorem j0_70656 : span TwoCoreFermatWindow.clears 70656 1536=true := append _ 70656 768 768 part70656 part71424
private theorem j0_72192 : span TwoCoreFermatWindow.clears 72192 1536=true := append _ 72192 768 768 part72192 part72960
private theorem j0_73728 : span TwoCoreFermatWindow.clears 73728 1536=true := append _ 73728 768 768 part73728 part74496
private theorem j0_75264 : span TwoCoreFermatWindow.clears 75264 1536=true := append _ 75264 768 768 part75264 part76032
private theorem j0_76800 : span TwoCoreFermatWindow.clears 76800 1536=true := append _ 76800 768 768 part76800 part77568
private theorem j0_78336 : span TwoCoreFermatWindow.clears 78336 1536=true := append _ 78336 768 768 part78336 part79104
private theorem j0_79872 : span TwoCoreFermatWindow.clears 79872 1536=true := append _ 79872 768 768 part79872 part80640
private theorem j0_81408 : span TwoCoreFermatWindow.clears 81408 1536=true := append _ 81408 768 768 part81408 part82176
private theorem j0_82944 : span TwoCoreFermatWindow.clears 82944 1536=true := append _ 82944 768 768 part82944 part83712
private theorem j0_84480 : span TwoCoreFermatWindow.clears 84480 1536=true := append _ 84480 768 768 part84480 part85248
private theorem j0_86016 : span TwoCoreFermatWindow.clears 86016 1536=true := append _ 86016 768 768 part86016 part86784
private theorem j0_87552 : span TwoCoreFermatWindow.clears 87552 1536=true := append _ 87552 768 768 part87552 part88320
private theorem j0_89088 : span TwoCoreFermatWindow.clears 89088 1536=true := append _ 89088 768 768 part89088 part89856
private theorem j0_90624 : span TwoCoreFermatWindow.clears 90624 1536=true := append _ 90624 768 768 part90624 part91392
private theorem j0_92160 : span TwoCoreFermatWindow.clears 92160 1536=true := append _ 92160 768 768 part92160 part92928
private theorem j0_93696 : span TwoCoreFermatWindow.clears 93696 1536=true := append _ 93696 768 768 part93696 part94464
private theorem j0_95232 : span TwoCoreFermatWindow.clears 95232 1536=true := append _ 95232 768 768 part95232 part96000
private theorem j0_96768 : span TwoCoreFermatWindow.clears 96768 1536=true := append _ 96768 768 768 part96768 part97536
private theorem j0_98304 : span TwoCoreFermatWindow.clears 98304 1536=true := append _ 98304 768 768 part98304 part99072
private theorem j0_99840 : span TwoCoreFermatWindow.clears 99840 1536=true := append _ 99840 768 768 part99840 part100608
private theorem j0_101376 : span TwoCoreFermatWindow.clears 101376 1536=true := append _ 101376 768 768 part101376 part102144
private theorem j0_102912 : span TwoCoreFermatWindow.clears 102912 1536=true := append _ 102912 768 768 part102912 part103680
private theorem j0_104448 : span TwoCoreFermatWindow.clears 104448 1536=true := append _ 104448 768 768 part104448 part105216
private theorem j0_105984 : span TwoCoreFermatWindow.clears 105984 1536=true := append _ 105984 768 768 part105984 part106752
private theorem j0_107520 : span TwoCoreFermatWindow.clears 107520 1536=true := append _ 107520 768 768 part107520 part108288
private theorem j0_109056 : span TwoCoreFermatWindow.clears 109056 1536=true := append _ 109056 768 768 part109056 part109824
private theorem j0_110592 : span TwoCoreFermatWindow.clears 110592 1536=true := append _ 110592 768 768 part110592 part111360
private theorem j0_112128 : span TwoCoreFermatWindow.clears 112128 1536=true := append _ 112128 768 768 part112128 part112896
private theorem j0_113664 : span TwoCoreFermatWindow.clears 113664 1536=true := append _ 113664 768 768 part113664 part114432
private theorem j0_115200 : span TwoCoreFermatWindow.clears 115200 1536=true := append _ 115200 768 768 part115200 part115968
private theorem j0_116736 : span TwoCoreFermatWindow.clears 116736 1536=true := append _ 116736 768 768 part116736 part117504
private theorem j0_118272 : span TwoCoreFermatWindow.clears 118272 1536=true := append _ 118272 768 768 part118272 part119040
private theorem j0_119808 : span TwoCoreFermatWindow.clears 119808 1536=true := append _ 119808 768 768 part119808 part120576
private theorem j0_121344 : span TwoCoreFermatWindow.clears 121344 1536=true := append _ 121344 768 768 part121344 part122112
private theorem j0_122880 : span TwoCoreFermatWindow.clears 122880 1536=true := append _ 122880 768 768 part122880 part123648
private theorem j0_124416 : span TwoCoreFermatWindow.clears 124416 1536=true := append _ 124416 768 768 part124416 part125184
private theorem j0_125952 : span TwoCoreFermatWindow.clears 125952 1536=true := append _ 125952 768 768 part125952 part126720
private theorem j0_127488 : span TwoCoreFermatWindow.clears 127488 1536=true := append _ 127488 768 768 part127488 part128256
private theorem j0_129024 : span TwoCoreFermatWindow.clears 129024 1536=true := append _ 129024 768 768 part129024 part129792
private theorem j0_130560 : span TwoCoreFermatWindow.clears 130560 1536=true := append _ 130560 768 768 part130560 part131328
private theorem j0_132096 : span TwoCoreFermatWindow.clears 132096 1536=true := append _ 132096 768 768 part132096 part132864
private theorem j0_133632 : span TwoCoreFermatWindow.clears 133632 1536=true := append _ 133632 768 768 part133632 part134400
private theorem j0_135168 : span TwoCoreFermatWindow.clears 135168 1536=true := append _ 135168 768 768 part135168 part135936
private theorem j0_136704 : span TwoCoreFermatWindow.clears 136704 1536=true := append _ 136704 768 768 part136704 part137472
private theorem j0_138240 : span TwoCoreFermatWindow.clears 138240 1536=true := append _ 138240 768 768 part138240 part139008
private theorem j0_139776 : span TwoCoreFermatWindow.clears 139776 1536=true := append _ 139776 768 768 part139776 part140544
private theorem j0_141312 : span TwoCoreFermatWindow.clears 141312 1536=true := append _ 141312 768 768 part141312 part142080
private theorem j0_142848 : span TwoCoreFermatWindow.clears 142848 1536=true := append _ 142848 768 768 part142848 part143616
private theorem j0_144384 : span TwoCoreFermatWindow.clears 144384 1536=true := append _ 144384 768 768 part144384 part145152
private theorem j0_145920 : span TwoCoreFermatWindow.clears 145920 1536=true := append _ 145920 768 768 part145920 part146688
private theorem j0_147456 : span TwoCoreFermatWindow.clears 147456 1536=true := append _ 147456 768 768 part147456 part148224
private theorem j0_148992 : span TwoCoreFermatWindow.clears 148992 1536=true := append _ 148992 768 768 part148992 part149760
private theorem j0_150528 : span TwoCoreFermatWindow.clears 150528 1536=true := append _ 150528 768 768 part150528 part151296
private theorem j0_152064 : span TwoCoreFermatWindow.clears 152064 1536=true := append _ 152064 768 768 part152064 part152832
private theorem j0_153600 : span TwoCoreFermatWindow.clears 153600 1536=true := append _ 153600 768 768 part153600 part154368
private theorem j0_155136 : span TwoCoreFermatWindow.clears 155136 1536=true := append _ 155136 768 768 part155136 part155904
private theorem j0_156672 : span TwoCoreFermatWindow.clears 156672 1536=true := append _ 156672 768 768 part156672 part157440
private theorem j0_158208 : span TwoCoreFermatWindow.clears 158208 1536=true := append _ 158208 768 768 part158208 part158976
private theorem j0_159744 : span TwoCoreFermatWindow.clears 159744 1536=true := append _ 159744 768 768 part159744 part160512
private theorem j0_161280 : span TwoCoreFermatWindow.clears 161280 1536=true := append _ 161280 768 768 part161280 part162048
private theorem j0_162816 : span TwoCoreFermatWindow.clears 162816 1536=true := append _ 162816 768 768 part162816 part163584
private theorem j0_164352 : span TwoCoreFermatWindow.clears 164352 1536=true := append _ 164352 768 768 part164352 part165120
private theorem j0_165888 : span TwoCoreFermatWindow.clears 165888 1536=true := append _ 165888 768 768 part165888 part166656
private theorem j0_167424 : span TwoCoreFermatWindow.clears 167424 1536=true := append _ 167424 768 768 part167424 part168192
private theorem j0_168960 : span TwoCoreFermatWindow.clears 168960 1536=true := append _ 168960 768 768 part168960 part169728
private theorem j0_170496 : span TwoCoreFermatWindow.clears 170496 1536=true := append _ 170496 768 768 part170496 part171264
private theorem j0_172032 : span TwoCoreFermatWindow.clears 172032 1536=true := append _ 172032 768 768 part172032 part172800
private theorem j0_173568 : span TwoCoreFermatWindow.clears 173568 1536=true := append _ 173568 768 768 part173568 part174336
private theorem j0_175104 : span TwoCoreFermatWindow.clears 175104 1536=true := append _ 175104 768 768 part175104 part175872
private theorem j0_176640 : span TwoCoreFermatWindow.clears 176640 1536=true := append _ 176640 768 768 part176640 part177408
private theorem j0_178176 : span TwoCoreFermatWindow.clears 178176 1536=true := append _ 178176 768 768 part178176 part178944
private theorem j0_179712 : span TwoCoreFermatWindow.clears 179712 1536=true := append _ 179712 768 768 part179712 part180480
private theorem j0_181248 : span TwoCoreFermatWindow.clears 181248 1536=true := append _ 181248 768 768 part181248 part182016
private theorem j0_182784 : span TwoCoreFermatWindow.clears 182784 1536=true := append _ 182784 768 768 part182784 part183552
private theorem j0_184320 : span TwoCoreFermatWindow.clears 184320 1536=true := append _ 184320 768 768 part184320 part185088
private theorem j0_185856 : span TwoCoreFermatWindow.clears 185856 1536=true := append _ 185856 768 768 part185856 part186624
private theorem j0_187392 : span TwoCoreFermatWindow.clears 187392 1536=true := append _ 187392 768 768 part187392 part188160
private theorem j0_188928 : span TwoCoreFermatWindow.clears 188928 1536=true := append _ 188928 768 768 part188928 part189696
private theorem j0_190464 : span TwoCoreFermatWindow.clears 190464 1536=true := append _ 190464 768 768 part190464 part191232
private theorem j0_192000 : span TwoCoreFermatWindow.clears 192000 1536=true := append _ 192000 768 768 part192000 part192768
private theorem j0_193536 : span TwoCoreFermatWindow.clears 193536 1536=true := append _ 193536 768 768 part193536 part194304
private theorem j0_195072 : span TwoCoreFermatWindow.clears 195072 1536=true := append _ 195072 768 768 part195072 part195840
private theorem j0_196608 : span TwoCoreFermatWindow.clears 196608 1536=true := append _ 196608 768 768 part196608 part197376
private theorem j0_198144 : span TwoCoreFermatWindow.clears 198144 1536=true := append _ 198144 768 768 part198144 part198912
private theorem j0_199680 : span TwoCoreFermatWindow.clears 199680 1536=true := append _ 199680 768 768 part199680 part200448
private theorem j0_201216 : span TwoCoreFermatWindow.clears 201216 1536=true := append _ 201216 768 768 part201216 part201984
private theorem j0_202752 : span TwoCoreFermatWindow.clears 202752 1536=true := append _ 202752 768 768 part202752 part203520
private theorem j0_204288 : span TwoCoreFermatWindow.clears 204288 1536=true := append _ 204288 768 768 part204288 part205056
private theorem j0_205824 : span TwoCoreFermatWindow.clears 205824 1536=true := append _ 205824 768 768 part205824 part206592
private theorem j0_207360 : span TwoCoreFermatWindow.clears 207360 1536=true := append _ 207360 768 768 part207360 part208128
private theorem j0_208896 : span TwoCoreFermatWindow.clears 208896 1536=true := append _ 208896 768 768 part208896 part209664
private theorem j0_210432 : span TwoCoreFermatWindow.clears 210432 1536=true := append _ 210432 768 768 part210432 part211200
private theorem j0_211968 : span TwoCoreFermatWindow.clears 211968 1536=true := append _ 211968 768 768 part211968 part212736
private theorem j0_213504 : span TwoCoreFermatWindow.clears 213504 1536=true := append _ 213504 768 768 part213504 part214272
private theorem j0_215040 : span TwoCoreFermatWindow.clears 215040 1536=true := append _ 215040 768 768 part215040 part215808
private theorem j0_216576 : span TwoCoreFermatWindow.clears 216576 1536=true := append _ 216576 768 768 part216576 part217344
private theorem j0_218112 : span TwoCoreFermatWindow.clears 218112 1536=true := append _ 218112 768 768 part218112 part218880
private theorem j0_219648 : span TwoCoreFermatWindow.clears 219648 1536=true := append _ 219648 768 768 part219648 part220416
private theorem j0_221184 : span TwoCoreFermatWindow.clears 221184 1536=true := append _ 221184 768 768 part221184 part221952
private theorem j0_222720 : span TwoCoreFermatWindow.clears 222720 1536=true := append _ 222720 768 768 part222720 part223488
private theorem j0_224256 : span TwoCoreFermatWindow.clears 224256 1536=true := append _ 224256 768 768 part224256 part225024
private theorem j0_225792 : span TwoCoreFermatWindow.clears 225792 1536=true := append _ 225792 768 768 part225792 part226560
private theorem j0_227328 : span TwoCoreFermatWindow.clears 227328 1536=true := append _ 227328 768 768 part227328 part228096
private theorem j0_228864 : span TwoCoreFermatWindow.clears 228864 1536=true := append _ 228864 768 768 part228864 part229632
private theorem j0_230400 : span TwoCoreFermatWindow.clears 230400 1536=true := append _ 230400 768 768 part230400 part231168
private theorem j0_231936 : span TwoCoreFermatWindow.clears 231936 1536=true := append _ 231936 768 768 part231936 part232704
private theorem j0_233472 : span TwoCoreFermatWindow.clears 233472 1536=true := append _ 233472 768 768 part233472 part234240
private theorem j0_235008 : span TwoCoreFermatWindow.clears 235008 1536=true := append _ 235008 768 768 part235008 part235776
private theorem j0_236544 : span TwoCoreFermatWindow.clears 236544 1536=true := append _ 236544 768 768 part236544 part237312
private theorem j0_238080 : span TwoCoreFermatWindow.clears 238080 1536=true := append _ 238080 768 768 part238080 part238848
private theorem j0_239616 : span TwoCoreFermatWindow.clears 239616 1536=true := append _ 239616 768 768 part239616 part240384
private theorem j0_241152 : span TwoCoreFermatWindow.clears 241152 1536=true := append _ 241152 768 768 part241152 part241920
private theorem j0_242688 : span TwoCoreFermatWindow.clears 242688 1536=true := append _ 242688 768 768 part242688 part243456
private theorem j0_244224 : span TwoCoreFermatWindow.clears 244224 1536=true := append _ 244224 768 768 part244224 part244992
private theorem j0_245760 : span TwoCoreFermatWindow.clears 245760 1536=true := append _ 245760 768 768 part245760 part246528
private theorem j0_247296 : span TwoCoreFermatWindow.clears 247296 1536=true := append _ 247296 768 768 part247296 part248064
private theorem j0_248832 : span TwoCoreFermatWindow.clears 248832 1536=true := append _ 248832 768 768 part248832 part249600
private theorem j0_250368 : span TwoCoreFermatWindow.clears 250368 1536=true := append _ 250368 768 768 part250368 part251136
private theorem j0_251904 : span TwoCoreFermatWindow.clears 251904 1536=true := append _ 251904 768 768 part251904 part252672
private theorem j0_253440 : span TwoCoreFermatWindow.clears 253440 1536=true := append _ 253440 768 768 part253440 part254208
private theorem j0_254976 : span TwoCoreFermatWindow.clears 254976 1536=true := append _ 254976 768 768 part254976 part255744
private theorem j0_256512 : span TwoCoreFermatWindow.clears 256512 1536=true := append _ 256512 768 768 part256512 part257280
private theorem j0_258048 : span TwoCoreFermatWindow.clears 258048 1536=true := append _ 258048 768 768 part258048 part258816
private theorem j0_259584 : span TwoCoreFermatWindow.clears 259584 1536=true := append _ 259584 768 768 part259584 part260352
private theorem j0_261120 : span TwoCoreFermatWindow.clears 261120 1536=true := append _ 261120 768 768 part261120 part261888
private theorem j0_262656 : span TwoCoreFermatWindow.clears 262656 1536=true := append _ 262656 768 768 part262656 part263424
private theorem j0_264192 : span TwoCoreFermatWindow.clears 264192 1536=true := append _ 264192 768 768 part264192 part264960
private theorem j0_265728 : span TwoCoreFermatWindow.clears 265728 1536=true := append _ 265728 768 768 part265728 part266496
private theorem j0_267264 : span TwoCoreFermatWindow.clears 267264 1536=true := append _ 267264 768 768 part267264 part268032
private theorem j0_268800 : span TwoCoreFermatWindow.clears 268800 1536=true := append _ 268800 768 768 part268800 part269568
private theorem j0_270336 : span TwoCoreFermatWindow.clears 270336 1536=true := append _ 270336 768 768 part270336 part271104
private theorem j0_271872 : span TwoCoreFermatWindow.clears 271872 1536=true := append _ 271872 768 768 part271872 part272640
private theorem j0_273408 : span TwoCoreFermatWindow.clears 273408 1536=true := append _ 273408 768 768 part273408 part274176
private theorem j0_274944 : span TwoCoreFermatWindow.clears 274944 1536=true := append _ 274944 768 768 part274944 part275712
private theorem j0_276480 : span TwoCoreFermatWindow.clears 276480 1536=true := append _ 276480 768 768 part276480 part277248
private theorem j0_278016 : span TwoCoreFermatWindow.clears 278016 1536=true := append _ 278016 768 768 part278016 part278784
private theorem j0_279552 : span TwoCoreFermatWindow.clears 279552 1536=true := append _ 279552 768 768 part279552 part280320
private theorem j0_281088 : span TwoCoreFermatWindow.clears 281088 1536=true := append _ 281088 768 768 part281088 part281856
private theorem j0_282624 : span TwoCoreFermatWindow.clears 282624 1536=true := append _ 282624 768 768 part282624 part283392
private theorem j0_284160 : span TwoCoreFermatWindow.clears 284160 1536=true := append _ 284160 768 768 part284160 part284928
private theorem j0_285696 : span TwoCoreFermatWindow.clears 285696 1536=true := append _ 285696 768 768 part285696 part286464
private theorem j0_287232 : span TwoCoreFermatWindow.clears 287232 1536=true := append _ 287232 768 768 part287232 part288000
private theorem j0_288768 : span TwoCoreFermatWindow.clears 288768 1536=true := append _ 288768 768 768 part288768 part289536
private theorem j0_290304 : span TwoCoreFermatWindow.clears 290304 1536=true := append _ 290304 768 768 part290304 part291072
private theorem j0_291840 : span TwoCoreFermatWindow.clears 291840 1536=true := append _ 291840 768 768 part291840 part292608
private theorem j0_293376 : span TwoCoreFermatWindow.clears 293376 1536=true := append _ 293376 768 768 part293376 part294144
private theorem j0_294912 : span TwoCoreFermatWindow.clears 294912 1536=true := append _ 294912 768 768 part294912 part295680
private theorem j0_296448 : span TwoCoreFermatWindow.clears 296448 1536=true := append _ 296448 768 768 part296448 part297216
private theorem j0_297984 : span TwoCoreFermatWindow.clears 297984 1536=true := append _ 297984 768 768 part297984 part298752
private theorem j0_299520 : span TwoCoreFermatWindow.clears 299520 1536=true := append _ 299520 768 768 part299520 part300288
private theorem j0_301056 : span TwoCoreFermatWindow.clears 301056 1536=true := append _ 301056 768 768 part301056 part301824
private theorem j0_302592 : span TwoCoreFermatWindow.clears 302592 1536=true := append _ 302592 768 768 part302592 part303360
private theorem j0_304128 : span TwoCoreFermatWindow.clears 304128 1536=true := append _ 304128 768 768 part304128 part304896
private theorem j0_305664 : span TwoCoreFermatWindow.clears 305664 1536=true := append _ 305664 768 768 part305664 part306432
private theorem j0_307200 : span TwoCoreFermatWindow.clears 307200 1536=true := append _ 307200 768 768 part307200 part307968
private theorem j0_308736 : span TwoCoreFermatWindow.clears 308736 1536=true := append _ 308736 768 768 part308736 part309504
private theorem j0_310272 : span TwoCoreFermatWindow.clears 310272 1536=true := append _ 310272 768 768 part310272 part311040
private theorem j0_311808 : span TwoCoreFermatWindow.clears 311808 1536=true := append _ 311808 768 768 part311808 part312576
private theorem j0_313344 : span TwoCoreFermatWindow.clears 313344 1536=true := append _ 313344 768 768 part313344 part314112
private theorem j0_314880 : span TwoCoreFermatWindow.clears 314880 1536=true := append _ 314880 768 768 part314880 part315648
private theorem j0_316416 : span TwoCoreFermatWindow.clears 316416 1536=true := append _ 316416 768 768 part316416 part317184
private theorem j0_317952 : span TwoCoreFermatWindow.clears 317952 1536=true := append _ 317952 768 768 part317952 part318720
private theorem j0_319488 : span TwoCoreFermatWindow.clears 319488 1536=true := append _ 319488 768 768 part319488 part320256
private theorem j0_321024 : span TwoCoreFermatWindow.clears 321024 1536=true := append _ 321024 768 768 part321024 part321792
private theorem j0_322560 : span TwoCoreFermatWindow.clears 322560 1536=true := append _ 322560 768 768 part322560 part323328
private theorem j0_324096 : span TwoCoreFermatWindow.clears 324096 1536=true := append _ 324096 768 768 part324096 part324864
private theorem j0_325632 : span TwoCoreFermatWindow.clears 325632 1536=true := append _ 325632 768 768 part325632 part326400
private theorem j0_327168 : span TwoCoreFermatWindow.clears 327168 1536=true := append _ 327168 768 768 part327168 part327936
private theorem j0_328704 : span TwoCoreFermatWindow.clears 328704 1536=true := append _ 328704 768 768 part328704 part329472
private theorem j0_330240 : span TwoCoreFermatWindow.clears 330240 1536=true := append _ 330240 768 768 part330240 part331008
private theorem j0_331776 : span TwoCoreFermatWindow.clears 331776 1536=true := append _ 331776 768 768 part331776 part332544
private theorem j0_333312 : span TwoCoreFermatWindow.clears 333312 1536=true := append _ 333312 768 768 part333312 part334080
private theorem j0_334848 : span TwoCoreFermatWindow.clears 334848 1536=true := append _ 334848 768 768 part334848 part335616
private theorem j0_336384 : span TwoCoreFermatWindow.clears 336384 1536=true := append _ 336384 768 768 part336384 part337152
private theorem j0_337920 : span TwoCoreFermatWindow.clears 337920 1536=true := append _ 337920 768 768 part337920 part338688
private theorem j0_339456 : span TwoCoreFermatWindow.clears 339456 1536=true := append _ 339456 768 768 part339456 part340224
private theorem j0_340992 : span TwoCoreFermatWindow.clears 340992 1536=true := append _ 340992 768 768 part340992 part341760
private theorem j0_342528 : span TwoCoreFermatWindow.clears 342528 1536=true := append _ 342528 768 768 part342528 part343296
private theorem j0_344064 : span TwoCoreFermatWindow.clears 344064 1536=true := append _ 344064 768 768 part344064 part344832
private theorem j0_345600 : span TwoCoreFermatWindow.clears 345600 1536=true := append _ 345600 768 768 part345600 part346368
private theorem j0_347136 : span TwoCoreFermatWindow.clears 347136 1536=true := append _ 347136 768 768 part347136 part347904
private theorem j0_348672 : span TwoCoreFermatWindow.clears 348672 854=true := append _ 348672 768 86 part348672 part349440
private theorem j1_0 : span TwoCoreFermatWindow.clears 0 3072=true := append _ 0 1536 1536 j0_0 j0_1536
private theorem j1_3072 : span TwoCoreFermatWindow.clears 3072 3072=true := append _ 3072 1536 1536 j0_3072 j0_4608
private theorem j1_6144 : span TwoCoreFermatWindow.clears 6144 3072=true := append _ 6144 1536 1536 j0_6144 j0_7680
private theorem j1_9216 : span TwoCoreFermatWindow.clears 9216 3072=true := append _ 9216 1536 1536 j0_9216 j0_10752
private theorem j1_12288 : span TwoCoreFermatWindow.clears 12288 3072=true := append _ 12288 1536 1536 j0_12288 j0_13824
private theorem j1_15360 : span TwoCoreFermatWindow.clears 15360 3072=true := append _ 15360 1536 1536 j0_15360 j0_16896
private theorem j1_18432 : span TwoCoreFermatWindow.clears 18432 3072=true := append _ 18432 1536 1536 j0_18432 j0_19968
private theorem j1_21504 : span TwoCoreFermatWindow.clears 21504 3072=true := append _ 21504 1536 1536 j0_21504 j0_23040
private theorem j1_24576 : span TwoCoreFermatWindow.clears 24576 3072=true := append _ 24576 1536 1536 j0_24576 j0_26112
private theorem j1_27648 : span TwoCoreFermatWindow.clears 27648 3072=true := append _ 27648 1536 1536 j0_27648 j0_29184
private theorem j1_30720 : span TwoCoreFermatWindow.clears 30720 3072=true := append _ 30720 1536 1536 j0_30720 j0_32256
private theorem j1_33792 : span TwoCoreFermatWindow.clears 33792 3072=true := append _ 33792 1536 1536 j0_33792 j0_35328
private theorem j1_36864 : span TwoCoreFermatWindow.clears 36864 3072=true := append _ 36864 1536 1536 j0_36864 j0_38400
private theorem j1_39936 : span TwoCoreFermatWindow.clears 39936 3072=true := append _ 39936 1536 1536 j0_39936 j0_41472
private theorem j1_43008 : span TwoCoreFermatWindow.clears 43008 3072=true := append _ 43008 1536 1536 j0_43008 j0_44544
private theorem j1_46080 : span TwoCoreFermatWindow.clears 46080 3072=true := append _ 46080 1536 1536 j0_46080 j0_47616
private theorem j1_49152 : span TwoCoreFermatWindow.clears 49152 3072=true := append _ 49152 1536 1536 j0_49152 j0_50688
private theorem j1_52224 : span TwoCoreFermatWindow.clears 52224 3072=true := append _ 52224 1536 1536 j0_52224 j0_53760
private theorem j1_55296 : span TwoCoreFermatWindow.clears 55296 3072=true := append _ 55296 1536 1536 j0_55296 j0_56832
private theorem j1_58368 : span TwoCoreFermatWindow.clears 58368 3072=true := append _ 58368 1536 1536 j0_58368 j0_59904
private theorem j1_61440 : span TwoCoreFermatWindow.clears 61440 3072=true := append _ 61440 1536 1536 j0_61440 j0_62976
private theorem j1_64512 : span TwoCoreFermatWindow.clears 64512 3072=true := append _ 64512 1536 1536 j0_64512 j0_66048
private theorem j1_67584 : span TwoCoreFermatWindow.clears 67584 3072=true := append _ 67584 1536 1536 j0_67584 j0_69120
private theorem j1_70656 : span TwoCoreFermatWindow.clears 70656 3072=true := append _ 70656 1536 1536 j0_70656 j0_72192
private theorem j1_73728 : span TwoCoreFermatWindow.clears 73728 3072=true := append _ 73728 1536 1536 j0_73728 j0_75264
private theorem j1_76800 : span TwoCoreFermatWindow.clears 76800 3072=true := append _ 76800 1536 1536 j0_76800 j0_78336
private theorem j1_79872 : span TwoCoreFermatWindow.clears 79872 3072=true := append _ 79872 1536 1536 j0_79872 j0_81408
private theorem j1_82944 : span TwoCoreFermatWindow.clears 82944 3072=true := append _ 82944 1536 1536 j0_82944 j0_84480
private theorem j1_86016 : span TwoCoreFermatWindow.clears 86016 3072=true := append _ 86016 1536 1536 j0_86016 j0_87552
private theorem j1_89088 : span TwoCoreFermatWindow.clears 89088 3072=true := append _ 89088 1536 1536 j0_89088 j0_90624
private theorem j1_92160 : span TwoCoreFermatWindow.clears 92160 3072=true := append _ 92160 1536 1536 j0_92160 j0_93696
private theorem j1_95232 : span TwoCoreFermatWindow.clears 95232 3072=true := append _ 95232 1536 1536 j0_95232 j0_96768
private theorem j1_98304 : span TwoCoreFermatWindow.clears 98304 3072=true := append _ 98304 1536 1536 j0_98304 j0_99840
private theorem j1_101376 : span TwoCoreFermatWindow.clears 101376 3072=true := append _ 101376 1536 1536 j0_101376 j0_102912
private theorem j1_104448 : span TwoCoreFermatWindow.clears 104448 3072=true := append _ 104448 1536 1536 j0_104448 j0_105984
private theorem j1_107520 : span TwoCoreFermatWindow.clears 107520 3072=true := append _ 107520 1536 1536 j0_107520 j0_109056
private theorem j1_110592 : span TwoCoreFermatWindow.clears 110592 3072=true := append _ 110592 1536 1536 j0_110592 j0_112128
private theorem j1_113664 : span TwoCoreFermatWindow.clears 113664 3072=true := append _ 113664 1536 1536 j0_113664 j0_115200
private theorem j1_116736 : span TwoCoreFermatWindow.clears 116736 3072=true := append _ 116736 1536 1536 j0_116736 j0_118272
private theorem j1_119808 : span TwoCoreFermatWindow.clears 119808 3072=true := append _ 119808 1536 1536 j0_119808 j0_121344
private theorem j1_122880 : span TwoCoreFermatWindow.clears 122880 3072=true := append _ 122880 1536 1536 j0_122880 j0_124416
private theorem j1_125952 : span TwoCoreFermatWindow.clears 125952 3072=true := append _ 125952 1536 1536 j0_125952 j0_127488
private theorem j1_129024 : span TwoCoreFermatWindow.clears 129024 3072=true := append _ 129024 1536 1536 j0_129024 j0_130560
private theorem j1_132096 : span TwoCoreFermatWindow.clears 132096 3072=true := append _ 132096 1536 1536 j0_132096 j0_133632
private theorem j1_135168 : span TwoCoreFermatWindow.clears 135168 3072=true := append _ 135168 1536 1536 j0_135168 j0_136704
private theorem j1_138240 : span TwoCoreFermatWindow.clears 138240 3072=true := append _ 138240 1536 1536 j0_138240 j0_139776
private theorem j1_141312 : span TwoCoreFermatWindow.clears 141312 3072=true := append _ 141312 1536 1536 j0_141312 j0_142848
private theorem j1_144384 : span TwoCoreFermatWindow.clears 144384 3072=true := append _ 144384 1536 1536 j0_144384 j0_145920
private theorem j1_147456 : span TwoCoreFermatWindow.clears 147456 3072=true := append _ 147456 1536 1536 j0_147456 j0_148992
private theorem j1_150528 : span TwoCoreFermatWindow.clears 150528 3072=true := append _ 150528 1536 1536 j0_150528 j0_152064
private theorem j1_153600 : span TwoCoreFermatWindow.clears 153600 3072=true := append _ 153600 1536 1536 j0_153600 j0_155136
private theorem j1_156672 : span TwoCoreFermatWindow.clears 156672 3072=true := append _ 156672 1536 1536 j0_156672 j0_158208
private theorem j1_159744 : span TwoCoreFermatWindow.clears 159744 3072=true := append _ 159744 1536 1536 j0_159744 j0_161280
private theorem j1_162816 : span TwoCoreFermatWindow.clears 162816 3072=true := append _ 162816 1536 1536 j0_162816 j0_164352
private theorem j1_165888 : span TwoCoreFermatWindow.clears 165888 3072=true := append _ 165888 1536 1536 j0_165888 j0_167424
private theorem j1_168960 : span TwoCoreFermatWindow.clears 168960 3072=true := append _ 168960 1536 1536 j0_168960 j0_170496
private theorem j1_172032 : span TwoCoreFermatWindow.clears 172032 3072=true := append _ 172032 1536 1536 j0_172032 j0_173568
private theorem j1_175104 : span TwoCoreFermatWindow.clears 175104 3072=true := append _ 175104 1536 1536 j0_175104 j0_176640
private theorem j1_178176 : span TwoCoreFermatWindow.clears 178176 3072=true := append _ 178176 1536 1536 j0_178176 j0_179712
private theorem j1_181248 : span TwoCoreFermatWindow.clears 181248 3072=true := append _ 181248 1536 1536 j0_181248 j0_182784
private theorem j1_184320 : span TwoCoreFermatWindow.clears 184320 3072=true := append _ 184320 1536 1536 j0_184320 j0_185856
private theorem j1_187392 : span TwoCoreFermatWindow.clears 187392 3072=true := append _ 187392 1536 1536 j0_187392 j0_188928
private theorem j1_190464 : span TwoCoreFermatWindow.clears 190464 3072=true := append _ 190464 1536 1536 j0_190464 j0_192000
private theorem j1_193536 : span TwoCoreFermatWindow.clears 193536 3072=true := append _ 193536 1536 1536 j0_193536 j0_195072
private theorem j1_196608 : span TwoCoreFermatWindow.clears 196608 3072=true := append _ 196608 1536 1536 j0_196608 j0_198144
private theorem j1_199680 : span TwoCoreFermatWindow.clears 199680 3072=true := append _ 199680 1536 1536 j0_199680 j0_201216
private theorem j1_202752 : span TwoCoreFermatWindow.clears 202752 3072=true := append _ 202752 1536 1536 j0_202752 j0_204288
private theorem j1_205824 : span TwoCoreFermatWindow.clears 205824 3072=true := append _ 205824 1536 1536 j0_205824 j0_207360
private theorem j1_208896 : span TwoCoreFermatWindow.clears 208896 3072=true := append _ 208896 1536 1536 j0_208896 j0_210432
private theorem j1_211968 : span TwoCoreFermatWindow.clears 211968 3072=true := append _ 211968 1536 1536 j0_211968 j0_213504
private theorem j1_215040 : span TwoCoreFermatWindow.clears 215040 3072=true := append _ 215040 1536 1536 j0_215040 j0_216576
private theorem j1_218112 : span TwoCoreFermatWindow.clears 218112 3072=true := append _ 218112 1536 1536 j0_218112 j0_219648
private theorem j1_221184 : span TwoCoreFermatWindow.clears 221184 3072=true := append _ 221184 1536 1536 j0_221184 j0_222720
private theorem j1_224256 : span TwoCoreFermatWindow.clears 224256 3072=true := append _ 224256 1536 1536 j0_224256 j0_225792
private theorem j1_227328 : span TwoCoreFermatWindow.clears 227328 3072=true := append _ 227328 1536 1536 j0_227328 j0_228864
private theorem j1_230400 : span TwoCoreFermatWindow.clears 230400 3072=true := append _ 230400 1536 1536 j0_230400 j0_231936
private theorem j1_233472 : span TwoCoreFermatWindow.clears 233472 3072=true := append _ 233472 1536 1536 j0_233472 j0_235008
private theorem j1_236544 : span TwoCoreFermatWindow.clears 236544 3072=true := append _ 236544 1536 1536 j0_236544 j0_238080
private theorem j1_239616 : span TwoCoreFermatWindow.clears 239616 3072=true := append _ 239616 1536 1536 j0_239616 j0_241152
private theorem j1_242688 : span TwoCoreFermatWindow.clears 242688 3072=true := append _ 242688 1536 1536 j0_242688 j0_244224
private theorem j1_245760 : span TwoCoreFermatWindow.clears 245760 3072=true := append _ 245760 1536 1536 j0_245760 j0_247296
private theorem j1_248832 : span TwoCoreFermatWindow.clears 248832 3072=true := append _ 248832 1536 1536 j0_248832 j0_250368
private theorem j1_251904 : span TwoCoreFermatWindow.clears 251904 3072=true := append _ 251904 1536 1536 j0_251904 j0_253440
private theorem j1_254976 : span TwoCoreFermatWindow.clears 254976 3072=true := append _ 254976 1536 1536 j0_254976 j0_256512
private theorem j1_258048 : span TwoCoreFermatWindow.clears 258048 3072=true := append _ 258048 1536 1536 j0_258048 j0_259584
private theorem j1_261120 : span TwoCoreFermatWindow.clears 261120 3072=true := append _ 261120 1536 1536 j0_261120 j0_262656
private theorem j1_264192 : span TwoCoreFermatWindow.clears 264192 3072=true := append _ 264192 1536 1536 j0_264192 j0_265728
private theorem j1_267264 : span TwoCoreFermatWindow.clears 267264 3072=true := append _ 267264 1536 1536 j0_267264 j0_268800
private theorem j1_270336 : span TwoCoreFermatWindow.clears 270336 3072=true := append _ 270336 1536 1536 j0_270336 j0_271872
private theorem j1_273408 : span TwoCoreFermatWindow.clears 273408 3072=true := append _ 273408 1536 1536 j0_273408 j0_274944
private theorem j1_276480 : span TwoCoreFermatWindow.clears 276480 3072=true := append _ 276480 1536 1536 j0_276480 j0_278016
private theorem j1_279552 : span TwoCoreFermatWindow.clears 279552 3072=true := append _ 279552 1536 1536 j0_279552 j0_281088
private theorem j1_282624 : span TwoCoreFermatWindow.clears 282624 3072=true := append _ 282624 1536 1536 j0_282624 j0_284160
private theorem j1_285696 : span TwoCoreFermatWindow.clears 285696 3072=true := append _ 285696 1536 1536 j0_285696 j0_287232
private theorem j1_288768 : span TwoCoreFermatWindow.clears 288768 3072=true := append _ 288768 1536 1536 j0_288768 j0_290304
private theorem j1_291840 : span TwoCoreFermatWindow.clears 291840 3072=true := append _ 291840 1536 1536 j0_291840 j0_293376
private theorem j1_294912 : span TwoCoreFermatWindow.clears 294912 3072=true := append _ 294912 1536 1536 j0_294912 j0_296448
private theorem j1_297984 : span TwoCoreFermatWindow.clears 297984 3072=true := append _ 297984 1536 1536 j0_297984 j0_299520
private theorem j1_301056 : span TwoCoreFermatWindow.clears 301056 3072=true := append _ 301056 1536 1536 j0_301056 j0_302592
private theorem j1_304128 : span TwoCoreFermatWindow.clears 304128 3072=true := append _ 304128 1536 1536 j0_304128 j0_305664
private theorem j1_307200 : span TwoCoreFermatWindow.clears 307200 3072=true := append _ 307200 1536 1536 j0_307200 j0_308736
private theorem j1_310272 : span TwoCoreFermatWindow.clears 310272 3072=true := append _ 310272 1536 1536 j0_310272 j0_311808
private theorem j1_313344 : span TwoCoreFermatWindow.clears 313344 3072=true := append _ 313344 1536 1536 j0_313344 j0_314880
private theorem j1_316416 : span TwoCoreFermatWindow.clears 316416 3072=true := append _ 316416 1536 1536 j0_316416 j0_317952
private theorem j1_319488 : span TwoCoreFermatWindow.clears 319488 3072=true := append _ 319488 1536 1536 j0_319488 j0_321024
private theorem j1_322560 : span TwoCoreFermatWindow.clears 322560 3072=true := append _ 322560 1536 1536 j0_322560 j0_324096
private theorem j1_325632 : span TwoCoreFermatWindow.clears 325632 3072=true := append _ 325632 1536 1536 j0_325632 j0_327168
private theorem j1_328704 : span TwoCoreFermatWindow.clears 328704 3072=true := append _ 328704 1536 1536 j0_328704 j0_330240
private theorem j1_331776 : span TwoCoreFermatWindow.clears 331776 3072=true := append _ 331776 1536 1536 j0_331776 j0_333312
private theorem j1_334848 : span TwoCoreFermatWindow.clears 334848 3072=true := append _ 334848 1536 1536 j0_334848 j0_336384
private theorem j1_337920 : span TwoCoreFermatWindow.clears 337920 3072=true := append _ 337920 1536 1536 j0_337920 j0_339456
private theorem j1_340992 : span TwoCoreFermatWindow.clears 340992 3072=true := append _ 340992 1536 1536 j0_340992 j0_342528
private theorem j1_344064 : span TwoCoreFermatWindow.clears 344064 3072=true := append _ 344064 1536 1536 j0_344064 j0_345600
private theorem j1_347136 : span TwoCoreFermatWindow.clears 347136 2390=true := append _ 347136 1536 854 j0_347136 j0_348672
private theorem j2_0 : span TwoCoreFermatWindow.clears 0 6144=true := append _ 0 3072 3072 j1_0 j1_3072
private theorem j2_6144 : span TwoCoreFermatWindow.clears 6144 6144=true := append _ 6144 3072 3072 j1_6144 j1_9216
private theorem j2_12288 : span TwoCoreFermatWindow.clears 12288 6144=true := append _ 12288 3072 3072 j1_12288 j1_15360
private theorem j2_18432 : span TwoCoreFermatWindow.clears 18432 6144=true := append _ 18432 3072 3072 j1_18432 j1_21504
private theorem j2_24576 : span TwoCoreFermatWindow.clears 24576 6144=true := append _ 24576 3072 3072 j1_24576 j1_27648
private theorem j2_30720 : span TwoCoreFermatWindow.clears 30720 6144=true := append _ 30720 3072 3072 j1_30720 j1_33792
private theorem j2_36864 : span TwoCoreFermatWindow.clears 36864 6144=true := append _ 36864 3072 3072 j1_36864 j1_39936
private theorem j2_43008 : span TwoCoreFermatWindow.clears 43008 6144=true := append _ 43008 3072 3072 j1_43008 j1_46080
private theorem j2_49152 : span TwoCoreFermatWindow.clears 49152 6144=true := append _ 49152 3072 3072 j1_49152 j1_52224
private theorem j2_55296 : span TwoCoreFermatWindow.clears 55296 6144=true := append _ 55296 3072 3072 j1_55296 j1_58368
private theorem j2_61440 : span TwoCoreFermatWindow.clears 61440 6144=true := append _ 61440 3072 3072 j1_61440 j1_64512
private theorem j2_67584 : span TwoCoreFermatWindow.clears 67584 6144=true := append _ 67584 3072 3072 j1_67584 j1_70656
private theorem j2_73728 : span TwoCoreFermatWindow.clears 73728 6144=true := append _ 73728 3072 3072 j1_73728 j1_76800
private theorem j2_79872 : span TwoCoreFermatWindow.clears 79872 6144=true := append _ 79872 3072 3072 j1_79872 j1_82944
private theorem j2_86016 : span TwoCoreFermatWindow.clears 86016 6144=true := append _ 86016 3072 3072 j1_86016 j1_89088
private theorem j2_92160 : span TwoCoreFermatWindow.clears 92160 6144=true := append _ 92160 3072 3072 j1_92160 j1_95232
private theorem j2_98304 : span TwoCoreFermatWindow.clears 98304 6144=true := append _ 98304 3072 3072 j1_98304 j1_101376
private theorem j2_104448 : span TwoCoreFermatWindow.clears 104448 6144=true := append _ 104448 3072 3072 j1_104448 j1_107520
private theorem j2_110592 : span TwoCoreFermatWindow.clears 110592 6144=true := append _ 110592 3072 3072 j1_110592 j1_113664
private theorem j2_116736 : span TwoCoreFermatWindow.clears 116736 6144=true := append _ 116736 3072 3072 j1_116736 j1_119808
private theorem j2_122880 : span TwoCoreFermatWindow.clears 122880 6144=true := append _ 122880 3072 3072 j1_122880 j1_125952
private theorem j2_129024 : span TwoCoreFermatWindow.clears 129024 6144=true := append _ 129024 3072 3072 j1_129024 j1_132096
private theorem j2_135168 : span TwoCoreFermatWindow.clears 135168 6144=true := append _ 135168 3072 3072 j1_135168 j1_138240
private theorem j2_141312 : span TwoCoreFermatWindow.clears 141312 6144=true := append _ 141312 3072 3072 j1_141312 j1_144384
private theorem j2_147456 : span TwoCoreFermatWindow.clears 147456 6144=true := append _ 147456 3072 3072 j1_147456 j1_150528
private theorem j2_153600 : span TwoCoreFermatWindow.clears 153600 6144=true := append _ 153600 3072 3072 j1_153600 j1_156672
private theorem j2_159744 : span TwoCoreFermatWindow.clears 159744 6144=true := append _ 159744 3072 3072 j1_159744 j1_162816
private theorem j2_165888 : span TwoCoreFermatWindow.clears 165888 6144=true := append _ 165888 3072 3072 j1_165888 j1_168960
private theorem j2_172032 : span TwoCoreFermatWindow.clears 172032 6144=true := append _ 172032 3072 3072 j1_172032 j1_175104
private theorem j2_178176 : span TwoCoreFermatWindow.clears 178176 6144=true := append _ 178176 3072 3072 j1_178176 j1_181248
private theorem j2_184320 : span TwoCoreFermatWindow.clears 184320 6144=true := append _ 184320 3072 3072 j1_184320 j1_187392
private theorem j2_190464 : span TwoCoreFermatWindow.clears 190464 6144=true := append _ 190464 3072 3072 j1_190464 j1_193536
private theorem j2_196608 : span TwoCoreFermatWindow.clears 196608 6144=true := append _ 196608 3072 3072 j1_196608 j1_199680
private theorem j2_202752 : span TwoCoreFermatWindow.clears 202752 6144=true := append _ 202752 3072 3072 j1_202752 j1_205824
private theorem j2_208896 : span TwoCoreFermatWindow.clears 208896 6144=true := append _ 208896 3072 3072 j1_208896 j1_211968
private theorem j2_215040 : span TwoCoreFermatWindow.clears 215040 6144=true := append _ 215040 3072 3072 j1_215040 j1_218112
private theorem j2_221184 : span TwoCoreFermatWindow.clears 221184 6144=true := append _ 221184 3072 3072 j1_221184 j1_224256
private theorem j2_227328 : span TwoCoreFermatWindow.clears 227328 6144=true := append _ 227328 3072 3072 j1_227328 j1_230400
private theorem j2_233472 : span TwoCoreFermatWindow.clears 233472 6144=true := append _ 233472 3072 3072 j1_233472 j1_236544
private theorem j2_239616 : span TwoCoreFermatWindow.clears 239616 6144=true := append _ 239616 3072 3072 j1_239616 j1_242688
private theorem j2_245760 : span TwoCoreFermatWindow.clears 245760 6144=true := append _ 245760 3072 3072 j1_245760 j1_248832
private theorem j2_251904 : span TwoCoreFermatWindow.clears 251904 6144=true := append _ 251904 3072 3072 j1_251904 j1_254976
private theorem j2_258048 : span TwoCoreFermatWindow.clears 258048 6144=true := append _ 258048 3072 3072 j1_258048 j1_261120
private theorem j2_264192 : span TwoCoreFermatWindow.clears 264192 6144=true := append _ 264192 3072 3072 j1_264192 j1_267264
private theorem j2_270336 : span TwoCoreFermatWindow.clears 270336 6144=true := append _ 270336 3072 3072 j1_270336 j1_273408
private theorem j2_276480 : span TwoCoreFermatWindow.clears 276480 6144=true := append _ 276480 3072 3072 j1_276480 j1_279552
private theorem j2_282624 : span TwoCoreFermatWindow.clears 282624 6144=true := append _ 282624 3072 3072 j1_282624 j1_285696
private theorem j2_288768 : span TwoCoreFermatWindow.clears 288768 6144=true := append _ 288768 3072 3072 j1_288768 j1_291840
private theorem j2_294912 : span TwoCoreFermatWindow.clears 294912 6144=true := append _ 294912 3072 3072 j1_294912 j1_297984
private theorem j2_301056 : span TwoCoreFermatWindow.clears 301056 6144=true := append _ 301056 3072 3072 j1_301056 j1_304128
private theorem j2_307200 : span TwoCoreFermatWindow.clears 307200 6144=true := append _ 307200 3072 3072 j1_307200 j1_310272
private theorem j2_313344 : span TwoCoreFermatWindow.clears 313344 6144=true := append _ 313344 3072 3072 j1_313344 j1_316416
private theorem j2_319488 : span TwoCoreFermatWindow.clears 319488 6144=true := append _ 319488 3072 3072 j1_319488 j1_322560
private theorem j2_325632 : span TwoCoreFermatWindow.clears 325632 6144=true := append _ 325632 3072 3072 j1_325632 j1_328704
private theorem j2_331776 : span TwoCoreFermatWindow.clears 331776 6144=true := append _ 331776 3072 3072 j1_331776 j1_334848
private theorem j2_337920 : span TwoCoreFermatWindow.clears 337920 6144=true := append _ 337920 3072 3072 j1_337920 j1_340992
private theorem j2_344064 : span TwoCoreFermatWindow.clears 344064 5462=true := append _ 344064 3072 2390 j1_344064 j1_347136
private theorem j3_0 : span TwoCoreFermatWindow.clears 0 12288=true := append _ 0 6144 6144 j2_0 j2_6144
private theorem j3_12288 : span TwoCoreFermatWindow.clears 12288 12288=true := append _ 12288 6144 6144 j2_12288 j2_18432
private theorem j3_24576 : span TwoCoreFermatWindow.clears 24576 12288=true := append _ 24576 6144 6144 j2_24576 j2_30720
private theorem j3_36864 : span TwoCoreFermatWindow.clears 36864 12288=true := append _ 36864 6144 6144 j2_36864 j2_43008
private theorem j3_49152 : span TwoCoreFermatWindow.clears 49152 12288=true := append _ 49152 6144 6144 j2_49152 j2_55296
private theorem j3_61440 : span TwoCoreFermatWindow.clears 61440 12288=true := append _ 61440 6144 6144 j2_61440 j2_67584
private theorem j3_73728 : span TwoCoreFermatWindow.clears 73728 12288=true := append _ 73728 6144 6144 j2_73728 j2_79872
private theorem j3_86016 : span TwoCoreFermatWindow.clears 86016 12288=true := append _ 86016 6144 6144 j2_86016 j2_92160
private theorem j3_98304 : span TwoCoreFermatWindow.clears 98304 12288=true := append _ 98304 6144 6144 j2_98304 j2_104448
private theorem j3_110592 : span TwoCoreFermatWindow.clears 110592 12288=true := append _ 110592 6144 6144 j2_110592 j2_116736
private theorem j3_122880 : span TwoCoreFermatWindow.clears 122880 12288=true := append _ 122880 6144 6144 j2_122880 j2_129024
private theorem j3_135168 : span TwoCoreFermatWindow.clears 135168 12288=true := append _ 135168 6144 6144 j2_135168 j2_141312
private theorem j3_147456 : span TwoCoreFermatWindow.clears 147456 12288=true := append _ 147456 6144 6144 j2_147456 j2_153600
private theorem j3_159744 : span TwoCoreFermatWindow.clears 159744 12288=true := append _ 159744 6144 6144 j2_159744 j2_165888
private theorem j3_172032 : span TwoCoreFermatWindow.clears 172032 12288=true := append _ 172032 6144 6144 j2_172032 j2_178176
private theorem j3_184320 : span TwoCoreFermatWindow.clears 184320 12288=true := append _ 184320 6144 6144 j2_184320 j2_190464
private theorem j3_196608 : span TwoCoreFermatWindow.clears 196608 12288=true := append _ 196608 6144 6144 j2_196608 j2_202752
private theorem j3_208896 : span TwoCoreFermatWindow.clears 208896 12288=true := append _ 208896 6144 6144 j2_208896 j2_215040
private theorem j3_221184 : span TwoCoreFermatWindow.clears 221184 12288=true := append _ 221184 6144 6144 j2_221184 j2_227328
private theorem j3_233472 : span TwoCoreFermatWindow.clears 233472 12288=true := append _ 233472 6144 6144 j2_233472 j2_239616
private theorem j3_245760 : span TwoCoreFermatWindow.clears 245760 12288=true := append _ 245760 6144 6144 j2_245760 j2_251904
private theorem j3_258048 : span TwoCoreFermatWindow.clears 258048 12288=true := append _ 258048 6144 6144 j2_258048 j2_264192
private theorem j3_270336 : span TwoCoreFermatWindow.clears 270336 12288=true := append _ 270336 6144 6144 j2_270336 j2_276480
private theorem j3_282624 : span TwoCoreFermatWindow.clears 282624 12288=true := append _ 282624 6144 6144 j2_282624 j2_288768
private theorem j3_294912 : span TwoCoreFermatWindow.clears 294912 12288=true := append _ 294912 6144 6144 j2_294912 j2_301056
private theorem j3_307200 : span TwoCoreFermatWindow.clears 307200 12288=true := append _ 307200 6144 6144 j2_307200 j2_313344
private theorem j3_319488 : span TwoCoreFermatWindow.clears 319488 12288=true := append _ 319488 6144 6144 j2_319488 j2_325632
private theorem j3_331776 : span TwoCoreFermatWindow.clears 331776 12288=true := append _ 331776 6144 6144 j2_331776 j2_337920
private theorem j4_0 : span TwoCoreFermatWindow.clears 0 24576=true := append _ 0 12288 12288 j3_0 j3_12288
private theorem j4_24576 : span TwoCoreFermatWindow.clears 24576 24576=true := append _ 24576 12288 12288 j3_24576 j3_36864
private theorem j4_49152 : span TwoCoreFermatWindow.clears 49152 24576=true := append _ 49152 12288 12288 j3_49152 j3_61440
private theorem j4_73728 : span TwoCoreFermatWindow.clears 73728 24576=true := append _ 73728 12288 12288 j3_73728 j3_86016
private theorem j4_98304 : span TwoCoreFermatWindow.clears 98304 24576=true := append _ 98304 12288 12288 j3_98304 j3_110592
private theorem j4_122880 : span TwoCoreFermatWindow.clears 122880 24576=true := append _ 122880 12288 12288 j3_122880 j3_135168
private theorem j4_147456 : span TwoCoreFermatWindow.clears 147456 24576=true := append _ 147456 12288 12288 j3_147456 j3_159744
private theorem j4_172032 : span TwoCoreFermatWindow.clears 172032 24576=true := append _ 172032 12288 12288 j3_172032 j3_184320
private theorem j4_196608 : span TwoCoreFermatWindow.clears 196608 24576=true := append _ 196608 12288 12288 j3_196608 j3_208896
private theorem j4_221184 : span TwoCoreFermatWindow.clears 221184 24576=true := append _ 221184 12288 12288 j3_221184 j3_233472
private theorem j4_245760 : span TwoCoreFermatWindow.clears 245760 24576=true := append _ 245760 12288 12288 j3_245760 j3_258048
private theorem j4_270336 : span TwoCoreFermatWindow.clears 270336 24576=true := append _ 270336 12288 12288 j3_270336 j3_282624
private theorem j4_294912 : span TwoCoreFermatWindow.clears 294912 24576=true := append _ 294912 12288 12288 j3_294912 j3_307200
private theorem j4_319488 : span TwoCoreFermatWindow.clears 319488 24576=true := append _ 319488 12288 12288 j3_319488 j3_331776
private theorem j5_0 : span TwoCoreFermatWindow.clears 0 49152=true := append _ 0 24576 24576 j4_0 j4_24576
private theorem j5_49152 : span TwoCoreFermatWindow.clears 49152 49152=true := append _ 49152 24576 24576 j4_49152 j4_73728
private theorem j5_98304 : span TwoCoreFermatWindow.clears 98304 49152=true := append _ 98304 24576 24576 j4_98304 j4_122880
private theorem j5_147456 : span TwoCoreFermatWindow.clears 147456 49152=true := append _ 147456 24576 24576 j4_147456 j4_172032
private theorem j5_196608 : span TwoCoreFermatWindow.clears 196608 49152=true := append _ 196608 24576 24576 j4_196608 j4_221184
private theorem j5_245760 : span TwoCoreFermatWindow.clears 245760 49152=true := append _ 245760 24576 24576 j4_245760 j4_270336
private theorem j5_294912 : span TwoCoreFermatWindow.clears 294912 49152=true := append _ 294912 24576 24576 j4_294912 j4_319488
private theorem j6_0 : span TwoCoreFermatWindow.clears 0 98304=true := append _ 0 49152 49152 j5_0 j5_49152
private theorem j6_98304 : span TwoCoreFermatWindow.clears 98304 98304=true := append _ 98304 49152 49152 j5_98304 j5_147456
private theorem j6_196608 : span TwoCoreFermatWindow.clears 196608 98304=true := append _ 196608 49152 49152 j5_196608 j5_245760
private theorem j6_294912 : span TwoCoreFermatWindow.clears 294912 54614=true := append _ 294912 49152 5462 j5_294912 j2_344064
private theorem j7_0 : span TwoCoreFermatWindow.clears 0 196608=true := append _ 0 98304 98304 j6_0 j6_98304
private theorem j7_196608 : span TwoCoreFermatWindow.clears 196608 152918=true := append _ 196608 98304 54614 j6_196608 j6_294912
private theorem j8_0 : span TwoCoreFermatWindow.clears 0 349526=true := append _ 0 196608 152918 j7_0 j7_196608
theorem certified : span TwoCoreFermatWindow.clears 0 349526=true := j8_0
#print axioms certified
end WindowChecks
