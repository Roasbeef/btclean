import BtcLean.Impl.ISA.RV64.EnginePushRejected
import BtcLean.Impl.ISA.RV64.ModelErrors
import BtcLean.Impl.ISA.RV64.ModelSetup

/-!
  # The premises about the errors of NewEngine in the example on RV64

  Checked claims:
  * The example memory holds the linked code and data that make an error of the tokenizer, of
    the test for a push-only script and of the witness rule.
  * The runtime of the example meets the contract of every call for such an error.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word rvData)

set_option maxRecDepth 65536

variable {c : Scene} {a x sp tok : Word} {n : Nat} {t : Word × Array (BitVec 8)}
  {r : Nat → Word} {m : Memory}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- An error changes nothing that the caller relies on. -/
theorem live_calm (h : live x) : calm x := by
  have at_ : root.toNat = 0xbfffffffffff60 := by decide
  unfold live at h
  unfold calm
  omega

/-- A range below the arena is kept. -/
theorem Low.calm (low : Low a n) : Span calm a n := low.live.mono fun _ => live_calm

/-- A range of the stack is kept. -/
private theorem stack_calm (low : 0x4070000 ≤ a.toNat) (high : a.toNat + n ≤ 2 ^ 64) :
    Span Model.calm a n :=
  interval high fun _ lo _ => .inr (.inr (low.trans lo))

/-- The writes of the tokenizer miss everything below the arena. -/
private theorem Low.away (low : Low a n)
    (local_ : 0x4000000 ≤ (Next.frame sp).toNat ∧ (Next.frame sp).toNat + 120 ≤ 2 ^ 64)
    (receiver : 0x4000000 ≤ tok.toNat ∧ tok.toNat + 88 ≤ 2 ^ 64) :
    (Next.writes sp tok).Away a n := by
  have spill : (Next.frame sp + 112).toNat = (Next.frame sp).toNat + 112 := by
    rw [BitVec.toNat_add]
    change (_ + 112) % _ = _
    omega
  exact ⟨low.apart local_.1 (by change (Next.frame sp).toNat + 104 ≤ _; omega),
    low.apart (by change _ ≤ (Next.frame sp + 112).toNat; omega)
      (by change (Next.frame sp + 112).toNat + 8 ≤ _; omega),
    low.apart receiver.1 receiver.2⟩

/-- Linked code for the making of an error. -/
private theorem image_at (h : Based m) (mem : t ∈ code)
    (local_ : 0x4000000 ≤ (Next.frame sp).toNat ∧ (Next.frame sp).toNat + 120 ≤ 2 ^ 64)
    (receiver : 0x4000000 ≤ tok.toNat ∧ tok.toNat + 88 ≤ 2 ^ 64) :
    (Next.writes sp tok).Image calm m t.1 t.2 :=
  have low := symbol_low (List.mem_append_left data mem)
  ⟨(coded h mem).1, low.calm, low.away local_ receiver⟩

/-- The code, the data and the stack for an error of the tokenizer. -/
private theorem layout_at (h : Based m)
    (local_ : 0x4070000 ≤ (Next.frame sp).toNat ∧ (Next.frame sp).toNat + 120 ≤ 2 ^ 64)
    (receiver : 0x4070000 ≤ tok.toNat ∧ tok.toNat + 88 ≤ 2 ^ 64)
    (above : (Next.frame sp).toNat + 104 ≤ tok.toNat) :
    Next.ErrorLayout calm permissions.readable m sp tok := by
  have low : 0x4000000 ≤ (Next.frame sp).toNat ∧ (Next.frame sp).toNat + 120 ≤ 2 ^ 64 := by
    omega
  have far : 0x4000000 ≤ tok.toNat ∧ tok.toNat + 88 ≤ 2 ^ 64 := by omega
  have place (k : Nat) (few : k ≤ 112) :
      (Next.frame sp + BitVec.ofNat 64 k).toNat = (Next.frame sp).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact {
    code := image_at h (t := (btcdRV64NextBase, btcdRV64Next)) (by find_symbol code) low far
    toString := image_at h (t := (btcdRV64ConcatString4TrampolineBase,
      btcdRV64ConcatString4Trampoline)) (by find_symbol code) low far
    toBox := image_at h (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
      (by find_symbol code) low far
    concat := image_at h (t := (btcdRV64ConcatString4Base, btcdRV64ConcatString4))
      (by find_symbol code) low far
    box := image_at h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code) low far
    names := (loop_image h).names
    table := Low.calm (by unfold Low; decide)
    records := Low.apart (by unfold Low; decide) low.1 (by omega)
    data := ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
    separate := fun j lt => by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    receiver := stack_calm receiver.1 receiver.2
    link := stack_calm local_.1 (by omega)
    saved := stack_calm (by
      rw [show (112 : Word) = BitVec.ofNat 64 112 from rfl, place _ le_rfl]
      omega) (by
      rw [show (112 : Word) = BitVec.ofNat 64 112 from rfl, place _ le_rfl]
      omega)
    localArea := stack_calm (by
      rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, place _ (by decide)]
      omega) (by
      rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, place _ (by decide)]
      omega)
    access := stacked (fun _ => readable_high) (by
      rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, place _ (by decide)]
      omega) (by
      rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, place _ (by decide)]
      omega)
    barrier := Low.calm (by unfold Low; decide)
    flag := Low.away (by unfold Low; decide) low far }

/-- Each opcode has a name that the tokenizer can read. -/
private theorem access_at (lined : (Next.frame sp).toNat % 8 = 0)
    (local_ : 0x4070000 ≤ (Next.frame sp).toNat ∧ (Next.frame sp).toNat + 120 ≤ 2 ^ 64)
    (op : UInt8) : Next.ErrorAccess permissions sp op := by
  have run {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
      TextAccess permissions t.1 t.2.size := by
    obtain ⟨even, -, low⟩ := code_low t mem
    refine ⟨even, interval (by omega) fun x lo hi => ?_⟩
    change x.toNat < 0x400000
    omega
  have spill : (Next.frame sp + 112).toNat = (Next.frame sp).toNat + 112 := by
    rw [BitVec.toNat_add]
    change (_ + 112) % _ = _
    omega
  exact {
    name := (opcode_low (n := 8) op 8 (by decide)).1.read (opcode_low (n := 8) op 8 (by decide)).2
    len := (opcode_low (n := 8) op 16 (by decide)).1.read
      (opcode_low (n := 8) op 16 (by decide)).2
    write := stacked (fun _ h => h) (by omega) (by omega)
    spill := ⟨by omega, stacked (fun _ => readable_high) (by omega) (by omega)⟩
    toString := run (t := (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline))
      (by find_symbol code)
    toBox := run (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
      (by find_symbol code) }

/-- The code and the data for an error of the tokenizer in the test of a script. -/
theorem error_image (h : Based m) : ErrorImage permissions live calm m root where
  support := {
    layout := layout_at h (by decide) (by decide) (by decide)
    access := access_at (by decide) (by decide)
    concat := (coded h (t := (btcdRV64ConcatString4Base, btcdRV64ConcatString4))
      (by find_symbol code)).2.1.2
    box := (coded h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)).2.1.2
    parser := image_at h (t := (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
      (by find_symbol code) (by decide) (by decide)
    link := stack_calm (by decide) (by decide) }
  toString := (coded h (t := (btcdRV64ConcatString4TrampolineBase,
    btcdRV64ConcatString4Trampoline)) (by find_symbol code)).2.2.1
  toBox := (coded h (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (by find_symbol code)).2.2.1
  concat := (coded h (t := (btcdRV64ConcatString4Base, btcdRV64ConcatString4))
    (by find_symbol code)).2.2.1
  box := (coded h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)).2.2.1
  engine := (symbol_low (t := (btcdRV64NewEngineBase, btcdRV64NewEngine))
    (List.mem_append_left data (by find_symbol code))).calm
  link := stack_calm (by decide) (by decide)

/-- The code and the data for an error in the test for a push-only script. -/
theorem push_error (h : Based m) (aside : Aside a n) :
    PushErrorImage permissions live calm m root a n where
  support := {
    layout := layout_at h (by decide) (by decide) (by decide)
    access := access_at (by decide) (by decide)
    concat := (coded h (t := (btcdRV64ConcatString4Base, btcdRV64ConcatString4))
      (by find_symbol code)).2.1.2
    box := (coded h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)).2.1.2
    code := (symbol_low (t := (btcdRV64PushOnlyBase, btcdRV64PushOnly))
      (List.mem_append_left data (by find_symbol code))).calm
    text := (symbol_low (t := (btcdRV64PushOnlyBase, btcdRV64PushOnly))
      (List.mem_append_left data (by find_symbol code))).apart (by decide) (by decide)
    script := aside.1.mono fun _ h => live_calm (given_live h)
    link := stack_calm (by decide) (by decide)
    caller := stack_calm (by decide) (by decide) }
  toString := (coded h (t := (btcdRV64ConcatString4TrampolineBase,
    btcdRV64ConcatString4Trampoline)) (by find_symbol code)).2.2
  toBox := coded h (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (by find_symbol code)
  concat := (coded h (t := (btcdRV64ConcatString4Base, btcdRV64ConcatString4))
    (by find_symbol code)).2.2
  box := (coded h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)).2.2
  table := described h (t := (btcdRV64ErrorITabBase, btcdRV64ErrorITab)) (by find_symbol data)
  protects _ := live_calm

/-- The code and the data for an error of the witness rule. -/
theorem refusal_image (h : Based m) : BuildWitness.Image permissions live m root where
  build := (native_image h).1.1
  test := (native_image h).1.2
  jump := coded h (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (by find_symbol code)
  box := coded h (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)
  table := described h (t := (btcdRV64ErrorITabBase, btcdRV64ErrorITab)) (by find_symbol data)

/-- The runtime answers the calls for an error of the tokenizer. -/
theorem error_responses : ErrorResponses permissions live calm respond root r m :=
  fun _ _ _ _ _ => error_runtime (by decide)

/-- The runtime answers the calls for an error in the test for a push-only script. -/
theorem push_responses {ptr cap : Word} {sig : List UInt8} :
    PushResponses permissions live calm respond root m r ptr cap sig :=
  fun _ _ _ => ⟨error_runtime (by decide), fun _ _ _ => box_runtime fun _ => live_calm⟩

/-- The runtime answers the call for an error of the witness rule. -/
theorem refusal_runtime : RefusalRuntime permissions live respond root r m := by
  intro vm pair main alt s u _ _
  refine box_runtime fun x mine => ?_
  rcases mine with mine | ⟨i, lt, rfl⟩
  · exact live_calm mine
  refine .inr (.inr ?_)
  have at_ : (BuildWitness.frame root).toNat = 0xbfffffffffff08 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
  omega

end BtcLean.Impl.ISA.RV64.Model
