import BtcLean.Impl.ISA.Spend.BodyHeld
import BtcLean.Impl.ISA.Spend.BodyShort
import BtcLean.Impl.ISA.X86.ModelClosing
import BtcLean.Impl.ISA.X86.OpCheckSigAgree

/-!
  # The assumptions about btcd's x86-64 engine for key scripts can be met

  The theorem about P2PK spends assumes facts about the caller's memory, the
  linked program, the Go runtime and the library functions. If two of them
  contradicted each other, the theorem would say nothing. This module gives a
  memory, a runtime and a library that meet all of them at once.

  Checked claims:
  * The example meets all assumptions for every transaction of at most 1 MiB of
    scripts, every index, every key script and every sequence of data pushes.
  * So btcd's engine agrees with the Script rule on the example, without any
    further assumption about the machine.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Fixed Lasting Place Image)

variable {body : TxBody} {i : Nat} {input : TxIn} {bytes pk : List UInt8} {flags : Script.Flags}
  {f : Flags} {ctx : SpendContext} {prior : List Script.Token} {sig key : Script.Token}

/-- A range outside the records is an input. -/
theorem fixed {a : Word} {n : Nat} (low : Low a n) :
    Span (Fixed permissions live old) a n := low.held

/-- A range between the scripts and the table of inputs. -/
private theorem root {a : Word} {n : Nat} (low : Low a n)
    (place : 0xf000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1000000) :
    Span (fun x => permissions.readable x ∧ Rooted x) a n := low.root place.1 place.2

/-- The linked program of the opcode. The inputs are only the bytes of the linked program. -/
theorem image_root (l : Fits body i input bytes pk) :
    Image permissions Rooted (start body i input bytes pk) where
  user := Model.user
  code t mem := linked_root l (t := t) (by simp only [code, List.mem_append, mem, true_or])
  driver t mem := linked_root l (t := t) (by
    simp only [code, List.mem_append, mem, true_or, or_true])
  writers t mem := linked_root l (t := t) (by
    simp only [code, List.mem_append, mem, true_or, or_true])
  lenders t mem := linked_root l (t := t) (by
    simp only [code, List.mem_append, mem, true_or, or_true])
  tags t mem := linked_root l (t := t) (by
    simp only [code, List.mem_append, mem, true_or, or_true])
  data t mem := constant_root l (t := t) (by simp only [data, List.mem_append, mem, true_or])
  types t mem := constant_root l (t := t) (by
    simp only [data, List.mem_append, mem, true_or, or_true])
  orders t mem := constant_root l (t := t) (by
    simp only [data, List.mem_append, mem, true_or, or_true])
  opcodes := {
    slot := root (by unfold Low; decide) (by decide)
    records := root (by unfold Low; decide) (by decide)
    hits := root (by unfold Low; decide) (by decide)
    barrier := root (by unfold Low; decide) (by decide)
    live := tables l
    off := read_zero (word_loaded l (field_mem (by simp [fields]))) }
  cell := root (by unfold Low; decide) (by decide)

/-- The linked program of the opcode. -/
theorem image (l : Fits body i input bytes pk) :
    Image permissions (Lasting live old) (start body i input bytes pk) :=
  (image_root l).steady fun _ h => ⟨rooted_lasting h, rfl⟩

/-- The example meets all assumptions about btcd's engine for key scripts. -/
theorem keyEntry (l : Fits ctx.tx.body i input bytes pk)
    (unlock : Spend.PushSequence bytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (few : prior.length ≤ 900) (paired : flags.witness = true → flags.p2sh = true) :
    OpCheckSig.KeyEntry permissions live respond arena.heap 4096 0 0 32 0 0
      (start ctx.tx.body i input bytes pk) (registers flags i pk) f old 0 0x400000 (pk := pk)
      (entry l) flags ctx prior sig key := by
  have seen := l.complete
  have same := Spend.TxRead.readBody seen
  have spans : Spend.TxRead.Spans (Fixed permissions live old)
      (start ctx.tx.body i input bytes pk) 0x2000 := by
    refine seen.spans ?_ (fixed (.inl (by decide))) fun x mine => ?_
    · have := (List.getElem?_eq_getElem seen.valid).symm.trans l.selected
      rw [Option.some.inj this, l.script]
      exact l.sigSmall
    unfold Spend.TxFixture.Held at mine
    have low : Low x 1 := by unfold Low; omega
    simpa using (fixed low).2 0 (by decide)
  have threadLow := fixed (a := thread + 16) (n := 8) (by unfold Low; decide)
  have used : arena.used (start ctx.tx.body i input bytes pk) = 0 := by
    have zero : Segment.field counter 0 ∈ segments := field_mem (by simp [fields])
    rw [GoBump.used, show arena.slot = counter from rfl, word_loaded l zero]
    exact Nat.min_eq_right (Nat.zero_le _)
  have guard : readLE (start ctx.tx.body i input bytes pk) (thread + 16) 8 = 0 :=
    word_loaded l (field_mem (by simp [fields]))
  exact {
    toKeyCaller := caller l unlock.parses lock.1 paired
    nocache := rfl
    spans := spans
    sized := ⟨seen.full, by
      rw [show registers flags i pk 7 = 0x2000 from rfl, same]
      exact l.bounds.short⟩
    body := same
    place := {
      held := area_held (by decide)
      aligned := by decide
      guard := ⟨(by decide : (thread + 16).toNat % 8 = 0), threadLow.mono fun _ h => h.1,
        threadLow.mono fun _ h => h.2⟩
      bound := by
        rw [show registers flags i pk 14 = thread from rfl, guard]
        decide }
    opcode := image l
    calls := by
      rw [respond_library]
      exact Services.calls usable le_rfl
    steady := by
      rw [respond_library]
      exact Services.steady arena
    deep := by decide
    later := fun vm pair main alt s ret => by
      obtain ⟨⟨rfl, rfl, rfl⟩, count⟩ := returned_place used ret
      obtain ⟨-, -, -, -, success⟩ := ret
      have called : arena.used (invoke s 0x400000).mem = 6070 := by
        refine Eq.trans ?_ count
        have top : s.regs 4 = old + 208 := success.2.1
        have same : readLE (invoke s 0x400000).mem counter 8 = readLE s.mem counter 8 := by
          change readLE (Btcd.RiscV.storeLE 8 s.mem (s.regs 4 - 8) 0x400000) counter 8 = _
          rw [top]
          exact DisjointRead.read_store (apart (by decide) (by decide) (.inr (by decide))) _ _
        unfold GoBump.used
        rw [show arena.slot = counter from rfl, same]
      refine ⟨apart (by decide) (by decide) (.inl (by decide)), ?_,
        apart (by decide) (by decide) (.inr (by decide)), Busy 6070,
        switch_live le_rfl (by decide), busy_arena (by decide) ?_ (by decide),
        called ▸ box_runtime (by rw [called]; decide), fun u w v via path call => ?_⟩
      · exact {
          read := interval (by decide) fun x lo hi =>
            have low := hi.trans_le (show (dupBase (child old)).toNat + 148 ≤ 2 ^ 47 by decide)
            ⟨low, Nat.le_trans (by decide) lo, low⟩
          write := interval (by decide) fun x lo hi =>
            have low := hi.trans_le (show (dupBase (child old)).toNat + 148 ≤ 2 ^ 47 by decide)
            ⟨low, (show 0x4000000 ≤ (dupBase (child old)).toNat by decide).trans lo, low⟩
          outside := fun a n alive away => live_apart alive away (by decide) (by decide)
          engine := apart (by decide) (by decide) (.inr (by decide))
          array := apart (by decide) (by decide) (.inr (by decide))
          items := interval (by decide) fun x lo hi =>
            have low := hi.trans_le (show (spot 61).toNat + 24 * 1003 ≤ 2 ^ 47 by decide)
            ⟨low, Nat.le_trans (by decide) lo, low⟩ }
      · rw [spot_nat (by decide)]
        omega
      obtain ⟨more, less, cached⟩ := converted via (by rw [called]; decide)
      rw [← frozen_used path, called] at more less
      have small := cost_small (cur := OpCheckSig.cursor (spot 55) (registers flags i pk))
        (q := OpCheckSig.operands (registers flags i pk) (spot 0) (entry l).script (entry l).cap
          (pushWidth prior) sig key) (script := pk)
        ((OpCheckSig.call_body call success spans).trans same) l.bounds l.pkSmall
        (unlock.bounds sig (by simp)).2
      refine ⟨⟨shared (by decide) more, cached_frozen path cached, small.trans ?_⟩,
        fun t bit answer done pushed effect => closes (by omega) more ?_ pushed effect⟩
      · change _ ≤ 8 * (0xf1fff800000 - arena.used v.mem)
        omega
      omega }

/-- Every transaction within the bounds fits in the example. -/
theorem fits_of (bounds : Spend.TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = bytes) (small : bytes.length ≤ 10000)
    (short : pk.length ≤ 10000) : Fits body i input bytes pk where
  bounds := bounds
  selected := selected
  script := script
  sigSmall := small
  pkSmall := short
  images := fits
  kept x mine := ite_eq_left (by unfold Spend.TxFixture.Region at mine; omega)

/-- btcd's NewEngine and Execute agree with the Script rule on the example,
without any assumption about the machine. The spend is any spend of a key script
by data pushes that fits in the example. -/
theorem agree_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes) (right : coin.output.scriptPubKey.code.val = pk)
    (allowed : flags.witness = false ∨ flags.p2sh = true ∧ (tx.inputWitness i).isEmpty = true)
    (unlock : Spend.PushSequence bytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : bytes.length ≤ 10000) (depth : prior.length ≤ 900) :
    ∃ vm pair main alt s, NewEngine.Returned permissions live respond old 0 vm pair main alt
        (registers flags i pk) f (start tx.body i input bytes pk) 0xc000 (word bytes.length)
        (word bytes.length) s ∧
      Served permissions (Responds respond) (fun t => t.pc = 0x400000 ∧ t.regs 4 = old + 208 ∧
        (t.regs 0 == 0) = scriptCheck flags coins i tx) (invoke s 0x400000) := by
  have l := fits_of bounds selected left small (lock.length_le.trans (by decide) : pk.length ≤ _)
  have h := keyEntry (f := f) (ctx := ⟨coins.map Coin.output, i, tx⟩) l unlock lock depth
    fun on => (allowed.resolve_left (by simp [on])).1
  have agree := OpCheckSig.agree_keyScript h ordered selected spent left right
    (allowed.imp_right And.right) unlock lock small depth
  exact agree

end BtcLean.Impl.ISA.X86.Model
