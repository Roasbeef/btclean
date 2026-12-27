import BtcLean.Impl.ISA.X86.Parse.OutputScript

/-!
  # One output in Core on x86-64

  A round of the output loop clears the next record, reads eight bytes for the
  amount and calls the script reader.

  Checked claims:
  * `outputRound`: the record holds the output that the decoder gives, or the
    function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word changes_copy copy_trans part_slice
  shown_slice taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt Room StreamAt StreamBlock output_short scriptRoom
  sizeLimit streamLimit word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e j : Word}
  {size n goal : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem outputRound (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 4472 4480 24)
    (spot : RowSpot H r a b h size 4472 4480 40 e heap)
    (stackTaken : H.Owned heap (r 4 - 4472#64) 4480) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (last : readLE heap (h + 8#64) 8 = e) (stop : readLE heap (h + 16#64) 8 = j) (more : j ≠ e)
    (left : Room H heap scriptRoom) (regs : OutputRegs r h n goal u) (u6 : u 6 = e) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 208#64, u, g, heap, fs⟩
      (OutputDone p lib H fs kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (a, 32) at streamOwned
  change Shown (reads p) 1 (b, size) at data
  change Shown (reads p) 8 (r 7, 16) at pairShown
  unfold streamLimit at limit
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readOutputs
  x_run code'
  refine leads_branch (fun no => absurd no more) fun _ => ?_
  x_run code' 256
  refine leads_pause (known := fun out => Changes [(e, 40), (h + 8#64, 8)] heap out ∧
    readLE out (e + 36#64) 4 = 0#64 ∧ readLE out (h + 8#64) 8 = e + 40#64 ∧
    ParseHost p lib H fs kind v out) ⟨by region, by x_fact; rfl, by x_fact, env⟩
    fun m1 ⟨stores, empty, last1, env⟩ => ?_
  have own : ∀ q ∈ [(e, 40), (h + 8#64, 8)], H.Owned heap q.1 q.2 := by
    simpa using ⟨rowTaken, taken_part headerTaken (by region)⟩
  have step1 := Since.changes (H := H) stores own
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region⟩)
    (by simpa using ⟨offBytes, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨offPair, by region⟩)
  have left1 := left.still step1
  have stack1 := step1.owned stackTaken
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have code' := code .readOutputs
  x_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  x_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · x_fail .readOutputs using code fail from stack1, (left1.less (by decide))
    exact .inr ⟨output_short (by omega), thrown⟩
  have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, 8) := shown_slice data (by omega)
  have offSrc : Apart (r 4 - 4472#64, 4480) (b + BitVec.ofNat 64 pos, 8) :=
    two.mono_right (part_slice (by omega))
  have offRow : Apart (e, 40) (b + BitVec.ofNat 64 pos, 8) :=
    offBytes.mono_right (part_slice (by omega))
  have offHead : Apart (h, 24) (b + BitVec.ofNat 64 pos, 8) :=
    six.mono_right (part_slice (by omega))
  have whole : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 4 - 4472#64, 4408)] 0 heap m1 :=
    step1.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl)⟩)
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out) (stores : Changes [(a, 32)] m1 out)
      (regs : OutputRegs r h n goal w) (w6 : w 6 = e + 40#64)
      (w1 : w 1 = readLE heap (b + BitVec.ofNat 64 pos) 8) (first : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 8)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 8 ∨ j = 0 ∧ rest.length = 8) :
      Leads p lib ⟨coreAMD64ReadOutputsBase + 391#64, w, g, out, fs⟩
        (OutputDone p lib H fs kind v r a b h e size n goal rest heap) := by
    have step2 := Since.changes (H := H) stores (by simpa using step1.owned objectTaken)
    have block : Copy heap out b b size := copy_trans
      (changes_copy stores (by simpa using off))
      (step1.copy dataTaken (by simpa using ⟨offBytes, by region⟩))
    refine outputScript env site spot stackTaken headerTaken
      (StreamBlock.advance feed.place spells fit (by omega) block
        (step2.owned (step1.owned objectTaken)) (step2.owned (step1.owned dataTaken)) first last'
        next place)
      (pair1.since step2 (by simpa using eight)) (whole.inside step2 (by simp [Covered, Part.refl]))
      (spells.take 8) (by omega) (by unfold sizeLimit; omega) (by x_fact) (by x_fact)
      (left1.still step2) regs w6 w1
  x_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 8 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code' 391
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 391
    refine finish (j := 0) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;>
      try x_fact
    simp [full]
  · x_run code' 391
    refine finish (j := pos + 8) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (.inl rfl) <;>
      try x_fact
    rw [show pos + 8 + (rest.length - 8) = pos + rest.length by omega]

end BtcLean.Impl.ISA.X86.Parse
