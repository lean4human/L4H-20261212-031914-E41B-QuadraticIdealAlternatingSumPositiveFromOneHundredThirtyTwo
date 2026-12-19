import IdealRowsLow00
import IdealRowsLow01
import IdealRowsLow02
import IdealRowsLow03
import IdealRowsLow04
import IdealRowsLow05
import IdealRowsLow06
import IdealRowsLow07
import IdealRowsLow08
import IdealRowsLow09
import IdealRowsLow10
import IdealRowsLow11
import IdealRowsLow12
import IdealRowsLow13
import IdealRowsLow14
import IdealRowsLow15
import IdealRowsLow16
import IdealRowsLow17
import IdealRowsLow18
import IdealRowsLow19
import IdealRowsLow20
import IdealRowsLow21
import IdealRowsLow22
import IdealRowsLow23
import IdealRowsLow24
import IdealRowsLow25
import IdealRowsLow26
import IdealRowsLow27
import IdealRowsHigh00
import IdealRowsHigh01
import IdealRowsHigh02
import IdealRowsHigh03
import IdealRowsHigh04
import IdealRowsHigh05
import IdealRowsHigh06
import IdealRowsHigh07
import IdealRowsHigh08
import IdealRowsHigh09
import IdealRowsHigh10
import IdealRowsHigh11
import IdealRowsHigh12
import IdealRowsHigh13
import IdealRowsHigh14
import IdealRowsHigh15
import IdealRowsHigh16
import IdealRowsHigh17
import IdealRowsHigh18
import IdealRowsHigh19
import IdealRowsHigh20
import IdealRowsHigh21
import IdealRowsHigh22
import IdealRowsHigh23
import IdealRowsHigh24
import IdealRowsHigh25
import IdealRowsHigh26
import IdealRowsHigh27
import IdealRowsHigh28
import IdealRowsHigh29
import IdealRowsHigh30
import IdealRowsHigh31
import IdealRowsHigh32
import IdealRowsHigh33
import IdealRowsHigh34
import IdealRowsHigh35
import IdealRowsHigh36
import IdealRowsHigh37
import IdealRowsHigh38
import IdealRowsHigh39
import IdealRowsHigh40
import IdealRowsHigh41
import IdealRowsHigh42
import IdealRowsHigh43
import IdealRowsHigh44
import IdealRowsHigh45
import IdealRowsHigh46
import IdealRowsHigh47
import IdealRowsHigh48
import IdealRowsHigh49
import IdealRowsHigh50
import IdealRowsHigh51
import IdealRowsHigh52
import IdealRowsHigh53
import IdealRowsHigh54
import IdealRowsHigh55
namespace SunIdealNumeric
theorem RLowPrefix00 : (List.range' 0 32).all checkR = true := by
  exact RLow00
theorem RLowPrefix01 : (List.range' 0 64).all checkR = true := by
  exact range_all_combine checkR 0 32 32 RLowPrefix00 RLow01
theorem RLowPrefix02 : (List.range' 0 96).all checkR = true := by
  exact range_all_combine checkR 0 64 32 RLowPrefix01 RLow02
theorem RLowPrefix03 : (List.range' 0 128).all checkR = true := by
  exact range_all_combine checkR 0 96 32 RLowPrefix02 RLow03
theorem RLowPrefix04 : (List.range' 0 160).all checkR = true := by
  exact range_all_combine checkR 0 128 32 RLowPrefix03 RLow04
theorem RLowPrefix05 : (List.range' 0 192).all checkR = true := by
  exact range_all_combine checkR 0 160 32 RLowPrefix04 RLow05
theorem RLowPrefix06 : (List.range' 0 224).all checkR = true := by
  exact range_all_combine checkR 0 192 32 RLowPrefix05 RLow06
theorem RLowPrefix07 : (List.range' 0 256).all checkR = true := by
  exact range_all_combine checkR 0 224 32 RLowPrefix06 RLow07
theorem RLowPrefix08 : (List.range' 0 288).all checkR = true := by
  exact range_all_combine checkR 0 256 32 RLowPrefix07 RLow08
theorem RLowPrefix09 : (List.range' 0 320).all checkR = true := by
  exact range_all_combine checkR 0 288 32 RLowPrefix08 RLow09
theorem RLowPrefix10 : (List.range' 0 352).all checkR = true := by
  exact range_all_combine checkR 0 320 32 RLowPrefix09 RLow10
theorem RLowPrefix11 : (List.range' 0 384).all checkR = true := by
  exact range_all_combine checkR 0 352 32 RLowPrefix10 RLow11
theorem RLowPrefix12 : (List.range' 0 416).all checkR = true := by
  exact range_all_combine checkR 0 384 32 RLowPrefix11 RLow12
theorem RLowPrefix13 : (List.range' 0 448).all checkR = true := by
  exact range_all_combine checkR 0 416 32 RLowPrefix12 RLow13
theorem RLowPrefix14 : (List.range' 0 480).all checkR = true := by
  exact range_all_combine checkR 0 448 32 RLowPrefix13 RLow14
theorem RLowPrefix15 : (List.range' 0 512).all checkR = true := by
  exact range_all_combine checkR 0 480 32 RLowPrefix14 RLow15
theorem RLowPrefix16 : (List.range' 0 544).all checkR = true := by
  exact range_all_combine checkR 0 512 32 RLowPrefix15 RLow16
theorem RLowPrefix17 : (List.range' 0 576).all checkR = true := by
  exact range_all_combine checkR 0 544 32 RLowPrefix16 RLow17
theorem RLowPrefix18 : (List.range' 0 608).all checkR = true := by
  exact range_all_combine checkR 0 576 32 RLowPrefix17 RLow18
theorem RLowPrefix19 : (List.range' 0 640).all checkR = true := by
  exact range_all_combine checkR 0 608 32 RLowPrefix18 RLow19
theorem RLowPrefix20 : (List.range' 0 672).all checkR = true := by
  exact range_all_combine checkR 0 640 32 RLowPrefix19 RLow20
theorem RLowPrefix21 : (List.range' 0 704).all checkR = true := by
  exact range_all_combine checkR 0 672 32 RLowPrefix20 RLow21
theorem RLowPrefix22 : (List.range' 0 736).all checkR = true := by
  exact range_all_combine checkR 0 704 32 RLowPrefix21 RLow22
theorem RLowPrefix23 : (List.range' 0 768).all checkR = true := by
  exact range_all_combine checkR 0 736 32 RLowPrefix22 RLow23
theorem RLowPrefix24 : (List.range' 0 800).all checkR = true := by
  exact range_all_combine checkR 0 768 32 RLowPrefix23 RLow24
theorem RLowPrefix25 : (List.range' 0 832).all checkR = true := by
  exact range_all_combine checkR 0 800 32 RLowPrefix24 RLow25
theorem RLowPrefix26 : (List.range' 0 864).all checkR = true := by
  exact range_all_combine checkR 0 832 32 RLowPrefix25 RLow26
theorem RLowPrefix27 : (List.range' 0 884).all checkR = true := by
  exact range_all_combine checkR 0 864 20 RLowPrefix26 RLow27
theorem RLowAll : (List.range' 0 884).all checkR = true := RLowPrefix27
theorem RHighPrefix00 : (List.range' 1 16).all (fun k => checkR (limit/k)) = true := by
  exact RHigh00
theorem RHighPrefix01 : (List.range' 1 32).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 16 16 RHighPrefix00 RHigh01
theorem RHighPrefix02 : (List.range' 1 48).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 32 16 RHighPrefix01 RHigh02
theorem RHighPrefix03 : (List.range' 1 64).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 48 16 RHighPrefix02 RHigh03
theorem RHighPrefix04 : (List.range' 1 80).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 64 16 RHighPrefix03 RHigh04
theorem RHighPrefix05 : (List.range' 1 96).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 80 16 RHighPrefix04 RHigh05
theorem RHighPrefix06 : (List.range' 1 112).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 96 16 RHighPrefix05 RHigh06
theorem RHighPrefix07 : (List.range' 1 128).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 112 16 RHighPrefix06 RHigh07
theorem RHighPrefix08 : (List.range' 1 144).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 128 16 RHighPrefix07 RHigh08
theorem RHighPrefix09 : (List.range' 1 160).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 144 16 RHighPrefix08 RHigh09
theorem RHighPrefix10 : (List.range' 1 176).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 160 16 RHighPrefix09 RHigh10
theorem RHighPrefix11 : (List.range' 1 192).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 176 16 RHighPrefix10 RHigh11
theorem RHighPrefix12 : (List.range' 1 208).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 192 16 RHighPrefix11 RHigh12
theorem RHighPrefix13 : (List.range' 1 224).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 208 16 RHighPrefix12 RHigh13
theorem RHighPrefix14 : (List.range' 1 240).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 224 16 RHighPrefix13 RHigh14
theorem RHighPrefix15 : (List.range' 1 256).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 240 16 RHighPrefix14 RHigh15
theorem RHighPrefix16 : (List.range' 1 272).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 256 16 RHighPrefix15 RHigh16
theorem RHighPrefix17 : (List.range' 1 288).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 272 16 RHighPrefix16 RHigh17
theorem RHighPrefix18 : (List.range' 1 304).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 288 16 RHighPrefix17 RHigh18
theorem RHighPrefix19 : (List.range' 1 320).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 304 16 RHighPrefix18 RHigh19
theorem RHighPrefix20 : (List.range' 1 336).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 320 16 RHighPrefix19 RHigh20
theorem RHighPrefix21 : (List.range' 1 352).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 336 16 RHighPrefix20 RHigh21
theorem RHighPrefix22 : (List.range' 1 368).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 352 16 RHighPrefix21 RHigh22
theorem RHighPrefix23 : (List.range' 1 384).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 368 16 RHighPrefix22 RHigh23
theorem RHighPrefix24 : (List.range' 1 400).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 384 16 RHighPrefix23 RHigh24
theorem RHighPrefix25 : (List.range' 1 416).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 400 16 RHighPrefix24 RHigh25
theorem RHighPrefix26 : (List.range' 1 432).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 416 16 RHighPrefix25 RHigh26
theorem RHighPrefix27 : (List.range' 1 448).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 432 16 RHighPrefix26 RHigh27
theorem RHighPrefix28 : (List.range' 1 464).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 448 16 RHighPrefix27 RHigh28
theorem RHighPrefix29 : (List.range' 1 480).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 464 16 RHighPrefix28 RHigh29
theorem RHighPrefix30 : (List.range' 1 496).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 480 16 RHighPrefix29 RHigh30
theorem RHighPrefix31 : (List.range' 1 512).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 496 16 RHighPrefix30 RHigh31
theorem RHighPrefix32 : (List.range' 1 528).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 512 16 RHighPrefix31 RHigh32
theorem RHighPrefix33 : (List.range' 1 544).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 528 16 RHighPrefix32 RHigh33
theorem RHighPrefix34 : (List.range' 1 560).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 544 16 RHighPrefix33 RHigh34
theorem RHighPrefix35 : (List.range' 1 576).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 560 16 RHighPrefix34 RHigh35
theorem RHighPrefix36 : (List.range' 1 592).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 576 16 RHighPrefix35 RHigh36
theorem RHighPrefix37 : (List.range' 1 608).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 592 16 RHighPrefix36 RHigh37
theorem RHighPrefix38 : (List.range' 1 624).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 608 16 RHighPrefix37 RHigh38
theorem RHighPrefix39 : (List.range' 1 640).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 624 16 RHighPrefix38 RHigh39
theorem RHighPrefix40 : (List.range' 1 656).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 640 16 RHighPrefix39 RHigh40
theorem RHighPrefix41 : (List.range' 1 672).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 656 16 RHighPrefix40 RHigh41
theorem RHighPrefix42 : (List.range' 1 688).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 672 16 RHighPrefix41 RHigh42
theorem RHighPrefix43 : (List.range' 1 704).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 688 16 RHighPrefix42 RHigh43
theorem RHighPrefix44 : (List.range' 1 720).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 704 16 RHighPrefix43 RHigh44
theorem RHighPrefix45 : (List.range' 1 736).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 720 16 RHighPrefix44 RHigh45
theorem RHighPrefix46 : (List.range' 1 752).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 736 16 RHighPrefix45 RHigh46
theorem RHighPrefix47 : (List.range' 1 768).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 752 16 RHighPrefix46 RHigh47
theorem RHighPrefix48 : (List.range' 1 784).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 768 16 RHighPrefix47 RHigh48
theorem RHighPrefix49 : (List.range' 1 800).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 784 16 RHighPrefix48 RHigh49
theorem RHighPrefix50 : (List.range' 1 816).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 800 16 RHighPrefix49 RHigh50
theorem RHighPrefix51 : (List.range' 1 832).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 816 16 RHighPrefix50 RHigh51
theorem RHighPrefix52 : (List.range' 1 848).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 832 16 RHighPrefix51 RHigh52
theorem RHighPrefix53 : (List.range' 1 864).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 848 16 RHighPrefix52 RHigh53
theorem RHighPrefix54 : (List.range' 1 880).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 864 16 RHighPrefix53 RHigh54
theorem RHighPrefix55 : (List.range' 1 883).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 1 880 3 RHighPrefix54 RHigh55
theorem RHighAll : (List.range' 1 883).all (fun k => checkR (limit/k)) = true := RHighPrefix55
theorem checkR_all : indices.all checkR = true := by
  unfold indices
  rw [List.range_eq_range', List.all_append, List.all_map]
  rw [RLowAll]
  change (true && (List.range' 1 883).all (fun k => checkR (limit/k))) = true
  rw [RHighAll]
  rfl
theorem ALowPrefix00 : (List.range' 0 32).all checkA = true := by
  exact ALow00
theorem ALowPrefix01 : (List.range' 0 64).all checkA = true := by
  exact range_all_combine checkA 0 32 32 ALowPrefix00 ALow01
theorem ALowPrefix02 : (List.range' 0 96).all checkA = true := by
  exact range_all_combine checkA 0 64 32 ALowPrefix01 ALow02
theorem ALowPrefix03 : (List.range' 0 128).all checkA = true := by
  exact range_all_combine checkA 0 96 32 ALowPrefix02 ALow03
theorem ALowPrefix04 : (List.range' 0 160).all checkA = true := by
  exact range_all_combine checkA 0 128 32 ALowPrefix03 ALow04
theorem ALowPrefix05 : (List.range' 0 192).all checkA = true := by
  exact range_all_combine checkA 0 160 32 ALowPrefix04 ALow05
theorem ALowPrefix06 : (List.range' 0 224).all checkA = true := by
  exact range_all_combine checkA 0 192 32 ALowPrefix05 ALow06
theorem ALowPrefix07 : (List.range' 0 256).all checkA = true := by
  exact range_all_combine checkA 0 224 32 ALowPrefix06 ALow07
theorem ALowPrefix08 : (List.range' 0 288).all checkA = true := by
  exact range_all_combine checkA 0 256 32 ALowPrefix07 ALow08
theorem ALowPrefix09 : (List.range' 0 320).all checkA = true := by
  exact range_all_combine checkA 0 288 32 ALowPrefix08 ALow09
theorem ALowPrefix10 : (List.range' 0 352).all checkA = true := by
  exact range_all_combine checkA 0 320 32 ALowPrefix09 ALow10
theorem ALowPrefix11 : (List.range' 0 384).all checkA = true := by
  exact range_all_combine checkA 0 352 32 ALowPrefix10 ALow11
theorem ALowPrefix12 : (List.range' 0 416).all checkA = true := by
  exact range_all_combine checkA 0 384 32 ALowPrefix11 ALow12
theorem ALowPrefix13 : (List.range' 0 448).all checkA = true := by
  exact range_all_combine checkA 0 416 32 ALowPrefix12 ALow13
theorem ALowPrefix14 : (List.range' 0 480).all checkA = true := by
  exact range_all_combine checkA 0 448 32 ALowPrefix13 ALow14
theorem ALowPrefix15 : (List.range' 0 512).all checkA = true := by
  exact range_all_combine checkA 0 480 32 ALowPrefix14 ALow15
theorem ALowPrefix16 : (List.range' 0 544).all checkA = true := by
  exact range_all_combine checkA 0 512 32 ALowPrefix15 ALow16
theorem ALowPrefix17 : (List.range' 0 576).all checkA = true := by
  exact range_all_combine checkA 0 544 32 ALowPrefix16 ALow17
theorem ALowPrefix18 : (List.range' 0 608).all checkA = true := by
  exact range_all_combine checkA 0 576 32 ALowPrefix17 ALow18
theorem ALowPrefix19 : (List.range' 0 640).all checkA = true := by
  exact range_all_combine checkA 0 608 32 ALowPrefix18 ALow19
theorem ALowPrefix20 : (List.range' 0 672).all checkA = true := by
  exact range_all_combine checkA 0 640 32 ALowPrefix19 ALow20
theorem ALowPrefix21 : (List.range' 0 704).all checkA = true := by
  exact range_all_combine checkA 0 672 32 ALowPrefix20 ALow21
theorem ALowPrefix22 : (List.range' 0 736).all checkA = true := by
  exact range_all_combine checkA 0 704 32 ALowPrefix21 ALow22
theorem ALowPrefix23 : (List.range' 0 768).all checkA = true := by
  exact range_all_combine checkA 0 736 32 ALowPrefix22 ALow23
theorem ALowPrefix24 : (List.range' 0 800).all checkA = true := by
  exact range_all_combine checkA 0 768 32 ALowPrefix23 ALow24
theorem ALowPrefix25 : (List.range' 0 832).all checkA = true := by
  exact range_all_combine checkA 0 800 32 ALowPrefix24 ALow25
theorem ALowPrefix26 : (List.range' 0 864).all checkA = true := by
  exact range_all_combine checkA 0 832 32 ALowPrefix25 ALow26
theorem ALowPrefix27 : (List.range' 0 884).all checkA = true := by
  exact range_all_combine checkA 0 864 20 ALowPrefix26 ALow27
theorem ALowAll : (List.range' 0 884).all checkA = true := ALowPrefix27
theorem AHighPrefix00 : (List.range' 1 16).all (fun k => checkA (limit/k)) = true := by
  exact AHigh00
theorem AHighPrefix01 : (List.range' 1 32).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 16 16 AHighPrefix00 AHigh01
theorem AHighPrefix02 : (List.range' 1 48).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 32 16 AHighPrefix01 AHigh02
theorem AHighPrefix03 : (List.range' 1 64).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 48 16 AHighPrefix02 AHigh03
theorem AHighPrefix04 : (List.range' 1 80).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 64 16 AHighPrefix03 AHigh04
theorem AHighPrefix05 : (List.range' 1 96).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 80 16 AHighPrefix04 AHigh05
theorem AHighPrefix06 : (List.range' 1 112).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 96 16 AHighPrefix05 AHigh06
theorem AHighPrefix07 : (List.range' 1 128).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 112 16 AHighPrefix06 AHigh07
theorem AHighPrefix08 : (List.range' 1 144).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 128 16 AHighPrefix07 AHigh08
theorem AHighPrefix09 : (List.range' 1 160).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 144 16 AHighPrefix08 AHigh09
theorem AHighPrefix10 : (List.range' 1 176).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 160 16 AHighPrefix09 AHigh10
theorem AHighPrefix11 : (List.range' 1 192).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 176 16 AHighPrefix10 AHigh11
theorem AHighPrefix12 : (List.range' 1 208).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 192 16 AHighPrefix11 AHigh12
theorem AHighPrefix13 : (List.range' 1 224).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 208 16 AHighPrefix12 AHigh13
theorem AHighPrefix14 : (List.range' 1 240).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 224 16 AHighPrefix13 AHigh14
theorem AHighPrefix15 : (List.range' 1 256).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 240 16 AHighPrefix14 AHigh15
theorem AHighPrefix16 : (List.range' 1 272).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 256 16 AHighPrefix15 AHigh16
theorem AHighPrefix17 : (List.range' 1 288).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 272 16 AHighPrefix16 AHigh17
theorem AHighPrefix18 : (List.range' 1 304).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 288 16 AHighPrefix17 AHigh18
theorem AHighPrefix19 : (List.range' 1 320).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 304 16 AHighPrefix18 AHigh19
theorem AHighPrefix20 : (List.range' 1 336).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 320 16 AHighPrefix19 AHigh20
theorem AHighPrefix21 : (List.range' 1 352).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 336 16 AHighPrefix20 AHigh21
theorem AHighPrefix22 : (List.range' 1 368).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 352 16 AHighPrefix21 AHigh22
theorem AHighPrefix23 : (List.range' 1 384).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 368 16 AHighPrefix22 AHigh23
theorem AHighPrefix24 : (List.range' 1 400).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 384 16 AHighPrefix23 AHigh24
theorem AHighPrefix25 : (List.range' 1 416).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 400 16 AHighPrefix24 AHigh25
theorem AHighPrefix26 : (List.range' 1 432).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 416 16 AHighPrefix25 AHigh26
theorem AHighPrefix27 : (List.range' 1 448).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 432 16 AHighPrefix26 AHigh27
theorem AHighPrefix28 : (List.range' 1 464).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 448 16 AHighPrefix27 AHigh28
theorem AHighPrefix29 : (List.range' 1 480).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 464 16 AHighPrefix28 AHigh29
theorem AHighPrefix30 : (List.range' 1 496).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 480 16 AHighPrefix29 AHigh30
theorem AHighPrefix31 : (List.range' 1 512).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 496 16 AHighPrefix30 AHigh31
theorem AHighPrefix32 : (List.range' 1 528).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 512 16 AHighPrefix31 AHigh32
theorem AHighPrefix33 : (List.range' 1 544).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 528 16 AHighPrefix32 AHigh33
theorem AHighPrefix34 : (List.range' 1 560).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 544 16 AHighPrefix33 AHigh34
theorem AHighPrefix35 : (List.range' 1 576).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 560 16 AHighPrefix34 AHigh35
theorem AHighPrefix36 : (List.range' 1 592).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 576 16 AHighPrefix35 AHigh36
theorem AHighPrefix37 : (List.range' 1 608).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 592 16 AHighPrefix36 AHigh37
theorem AHighPrefix38 : (List.range' 1 624).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 608 16 AHighPrefix37 AHigh38
theorem AHighPrefix39 : (List.range' 1 640).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 624 16 AHighPrefix38 AHigh39
theorem AHighPrefix40 : (List.range' 1 656).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 640 16 AHighPrefix39 AHigh40
theorem AHighPrefix41 : (List.range' 1 672).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 656 16 AHighPrefix40 AHigh41
theorem AHighPrefix42 : (List.range' 1 688).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 672 16 AHighPrefix41 AHigh42
theorem AHighPrefix43 : (List.range' 1 704).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 688 16 AHighPrefix42 AHigh43
theorem AHighPrefix44 : (List.range' 1 720).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 704 16 AHighPrefix43 AHigh44
theorem AHighPrefix45 : (List.range' 1 736).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 720 16 AHighPrefix44 AHigh45
theorem AHighPrefix46 : (List.range' 1 752).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 736 16 AHighPrefix45 AHigh46
theorem AHighPrefix47 : (List.range' 1 768).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 752 16 AHighPrefix46 AHigh47
theorem AHighPrefix48 : (List.range' 1 784).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 768 16 AHighPrefix47 AHigh48
theorem AHighPrefix49 : (List.range' 1 800).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 784 16 AHighPrefix48 AHigh49
theorem AHighPrefix50 : (List.range' 1 816).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 800 16 AHighPrefix49 AHigh50
theorem AHighPrefix51 : (List.range' 1 832).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 816 16 AHighPrefix50 AHigh51
theorem AHighPrefix52 : (List.range' 1 848).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 832 16 AHighPrefix51 AHigh52
theorem AHighPrefix53 : (List.range' 1 864).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 848 16 AHighPrefix52 AHigh53
theorem AHighPrefix54 : (List.range' 1 880).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 864 16 AHighPrefix53 AHigh54
theorem AHighPrefix55 : (List.range' 1 883).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 1 880 3 AHighPrefix54 AHigh55
theorem AHighAll : (List.range' 1 883).all (fun k => checkA (limit/k)) = true := AHighPrefix55
theorem checkA_all : indices.all checkA = true := by
  unfold indices
  rw [List.range_eq_range', List.all_append, List.all_map]
  rw [ALowAll]
  change (true && (List.range' 1 883).all (fun k => checkA (limit/k))) = true
  rw [AHighAll]
  rfl
end SunIdealNumeric
