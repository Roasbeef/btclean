import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Copied
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.X86.Chain.CopyLoop
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Run

/-!
# `GetCoin` copies the script on x86-64

The function stores the size in the script object. Then it copies the bytes to their place.

Checked claims:

* `giveBytes`: the caller's object has the script of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinSource Since Spells TempPlace TempScript Unused
  changes_copy add_sub_cancel_word changes_frozen coinScriptLimit ends_apart mem_block part_slice
  scriptBlock sizeWord taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs value origin x d e : Word}
  {data : List UInt8} {r u : Nat → Word} {f : Flags} {m₀ m heap : Memory}

set_option maxRecDepth 65536 in
/-- The size and the bytes. -/
theorem giveBytes (call : GiveCall p H r m)
    (source : CoinSource (user p) H (giveRanges r) x value origin data d m)
    (run : GiveRun p lib H fs value 1 r m₀ m x u heap) (u14 : u 14 = r 2 + 8#64) (u12 : u 12 = d)
    (u15 : u 15 = d + BitVec.ofNat 64 data.length) (u1 : u 1 = BitVec.ofNat 64 data.length)
    (u13 : u 13 = if data.length ≤ 28 then 0#64 else 29#64)
    (place : TempPlace (user p) H (r 2, 48) m (r 2 + 8#64) data.length e heap) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 167#64, u, f, heap, fs⟩
      (Reached (coreAMD64CacheGetCoinBase + 218#64) fs fun q out =>
        GiveRun p lib H fs value 1 r m₀ m x q out ∧
          TempScript (user p) H (r 2 + 8#64) data e out ∧
          ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b) := by
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have setting := run.frame.setting
  have df := run.frame.df
  have u3 := run.frame.u3
  have since := run.since
  have few : data.length ≤ 10000 := source.few
  obtain ⟨shown, textTaken, textOff⟩ := source.text
  have spells := (source.after since).script.same
  have object := call.object
  have objectTaken := call.objectTaken
  have word : ∀ n : Nat, n < 2 ^ 31 →
      ((BitVec.ofNat 64 n).setWidth 32).toNat = n := fun n lt => by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have total : BitVec.setWidth 64 (BitVec.setWidth 32 (if data.length ≤ 28 then 0#64 else 29#64) +
      BitVec.setWidth 32 (BitVec.ofNat 64 data.length)) = sizeWord data.length := by
    unfold sizeWord
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, word _ (by omega)]
    split <;> simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega
  have code' := setting.code .cacheGetCoin
  have write : RV64.Span (writes p) (r 2) 48 := object.write
  have read : RV64.Span (reads p) (r 2) 48 := object.read
  clear run call setting
  x_run code' 218 200
  have cond : (BitVec.setWidth 32 (if data.length ≤ 28 then 0#64 else 29#64) +
      BitVec.setWidth 32 (BitVec.ofNat 64 data.length)).toNat ≤ 28 ↔ data.length ≤ 28 := by
    have eq := congrArg BitVec.toNat total
    rw [BitVec.toNat_setWidth_of_le (by decide), sizeWord, BitVec.toNat_ofNat] at eq
    rw [eq]
    split <;> omega
  rw [total]
  simp only [cond]
  have stores : Changes [(r 2 + 36#64, 4)] heap
      (Btcd.RiscV.storeLE 4 heap (r 2 + 36#64) (sizeWord data.length)) := by region
  have size : readLE (Btcd.RiscV.storeLE 4 heap (r 2 + 36#64) (sizeWord data.length))
      (r 2 + 36#64) 4 = sizeWord data.length := by
    rw [← total]
    x_fact
    simp only [BitVec.ushiftRight_zero,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]
  have ptr : readLE (Btcd.RiscV.storeLE 4 heap (r 2 + 36#64) (sizeWord data.length))
      (r 2 + 8#64) 8 = readLE heap (r 2 + 8#64) 8 := by x_fact
  generalize Btcd.RiscV.storeLE 4 heap (r 2 + 36#64) (sizeWord data.length) = mid
    at stores size ptr ⊢
  have part : Part (r 2 + 36#64, 4) (r 2, 48) := part_slice (o := 36) (by omega)
  have step : Since H [] [(r 2 + 36#64, 4)] 0 heap mid :=
    Since.changes stores (by simpa using taken_part (since.owned objectTaken) part)
  have still : Frozen (user p) heap mid := changes_frozen stores (by simpa using by region)
  have code' := ((next ()).frame.setting.frozen still).code .cacheGetCoin
  have sinceMid : Since H [] (giveRanges r) 1 m mid :=
    since.trans step (by simp) (by simpa using .inl (.inr part))
  have place' := place.after step fun _ => ptr
  have away : Apart (d, data.length) (r 2 + 36#64, 4) := by
    have := (textOff (r 2, 48) (.tail _ (.head _))).symm
    exact this.mono_right part
  have spellsMid : Spells d data mid :=
    spells.copied (changes_copy stores (by simpa using away.symm))
  have gap : Apart (e, data.length) (d, data.length) := by
    rcases place'.place with ⟨short, rfl⟩ | ⟨-, -, -, -, fresh⟩
    · exact (textOff (r 2, 48) (.tail _ (.head _))).mono
        ((Part.head (by omega)).trans (part_slice (a := r 2) (n := 48) (o := 8) (k := 40)
          (by omega)))
    · exact fresh.apart textTaken
  have sizePart : Part (r 2 + 36#64, 4) (r 2 + 8#64, 40) := by
    have := object.read
    region
  have finish (q : Nat → Word) (out : Memory) (copy : Changes [(e, data.length)] mid out)
      (spelled : Spells e data out) (kept : Keeps giveKept q u) (dfq : Forward q) :
      GiveRun p lib H fs value 1 r m₀ m x q out ∧
        TempScript (user p) H (r 2 + 8#64) data e out ∧
          ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b := by
    have away : Apart (e, data.length) (r 2 + 36#64, 4) := place'.off
      (part_slice (o := 36) (by omega)) (by
        have := object.read
        region)
    have size' : readLE out (r 2 + 36#64) 4 = sizeWord data.length :=
      (read_copied (changes_copy copy (by simpa using away))).trans size
    have still' : Frozen (user p) mid out := changes_frozen copy (by simpa using place'.own.write)
    have more : Since H [] [(e, data.length)] 0 mid out :=
      Since.changes copy (by simpa using place'.used sinceMid)
    have both : Since H [] [(r 2 + 36#64, 4), (e, data.length)] 0 heap out :=
      (step.parts (T := [(r 2 + 36#64, 4), (e, data.length)]) (by simpa using .inl .refl)).trans
        more (by simp) (by simpa using .inl (.inr .refl))
    refine ⟨(next ()).next (k := 0) (start ()) both (still.trans still')
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .tail _ (.head _), sizePart⟩,
        List.forall_mem_singleton.mpr ?_⟩) dfq kept,
      (place'.fill sinceMid copy).script ?_ spelled, fun b mem => ?_⟩
    · rcases place'.place with ⟨short, rfl⟩ | ⟨-, -, -, -, fresh⟩
      · exact .inl ⟨_, .tail _ (.head _), .head (by omega)⟩
      · exact .inr fresh
    · rw [BitVec.add_assoc]
      exact size'
    · obtain ⟨long, rfl⟩ := mem_block.mp mem
      obtain ⟨-, nonzero, -, -, fresh⟩ := place'.place.resolve_left fun h => absurd h.1 (by omega)
      exact ⟨nonzero, fresh⟩
  have rest (q : Nat → Word) (g : Flags) (q0 : q 0 = 0#64) (q12 : q 12 = d) (q14 : q 14 = e)
      (q1 : q 1 = BitVec.ofNat 64 data.length) (kept : Keeps giveKept q u) (dfq : Forward q) :
      Leads p lib ⟨if d = d + BitVec.ofNat 64 data.length then coreAMD64CacheGetCoinBase + 218#64
          else coreAMD64CacheGetCoinBase + 197#64, q, g, mid, fs⟩
        (Reached (coreAMD64CacheGetCoinBase + 218#64) fs fun q out =>
          GiveRun p lib H fs value 1 r m₀ m x q out ∧
            TempScript (user p) H (r 2 + 8#64) data e out ∧
              ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b) := by
    by_cases empty : data = []
    · rw [ite_eq_left (by rw [empty]; exact (BitVec.add_zero _).symm)]
      exact reached (finish _ _ .refl (by rw [empty]; exact fun i lt => absurd lt (Nat.not_lt_zero
        i)) kept dfq)
    have pos : 0 < data.length := List.length_pos_iff.mpr empty
    rw [ite_eq_right fun eq => ends_apart pos (by omega) eq.symm]
    x_run code' 218 200
    have loaded : Linked p CoreCoinsAMD64.image mid :=
      ((next ()).frame.setting.frozen still).code
    have round (i : Nat) (v : Nat → Word) (g : Flags) (now : Memory) (lt : i < data.length)
        (same : Frozen (user p) mid now) (from_ : Shown (reads p) 1 (d + BitVec.ofNat 64 i, 1))
        (to_ : Owned (reads p) (writes p) 1 (e + BitVec.ofNat 64 i, 1))
        (held : v 0 = BitVec.ofNat 64 i ∧ v 12 = d ∧ v 14 = e ∧
          v 1 = BitVec.ofNat 64 data.length ∧ Keeps giveKept v u ∧ Forward v) :
        Leads p lib ⟨coreAMD64CacheGetCoinBase + 200#64, v, g, now, fs⟩ fun t =>
          t.pc = (if i + 1 = data.length then coreAMD64CacheGetCoinBase + 218#64
              else coreAMD64CacheGetCoinBase + 200#64) ∧ t.fsBase = fs ∧
            Changes [(e + BitVec.ofNat 64 i, 1)] now t.mem ∧
            readLE t.mem (e + BitVec.ofNat 64 i) 1 = readLE now (d + BitVec.ofNat 64 i) 1 ∧
            (t.regs 0 = BitVec.ofNat 64 (i + 1) ∧ t.regs 12 = d ∧ t.regs 14 = e ∧
              t.regs 1 = BitVec.ofNat 64 data.length ∧ Keeps giveKept t.regs u ∧
              Forward t.regs) := by
      obtain ⟨v0, v12, v14, v1, held, dfv⟩ := held
      have code := (loaded.frozen same) .cacheGetCoin
      have read : RV64.Span (reads p) (d + BitVec.ofNat 64 i) 1 := from_.read
      have write : RV64.Span (writes p) (e + BitVec.ofNat 64 i) 1 := to_.write
      x_run code 218 200
      have ends : BitVec.ofNat 64 data.length = BitVec.ofNat 64 i + 1#64 ↔
          i + 1 = data.length := by
        rw [← BitVec.ofNat_add]
        refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      refine .done ⟨by simp only [ends]; rfl, rfl, by dsimp only; region,
        by dsimp only; x_fact; exact clip_byte _ _,
        (BitVec.ofNat_add i 1).symm, v12, v14, v1, fun j mem => ?_, dfv⟩
      obtain rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 := by simpa using mem
      all_goals exact held _ (by decide)
    refine from_there (leads_byteLoop (R := fun i v => v 0 = BitVec.ofNat 64 i ∧ v 12 = d ∧
      v 14 = e ∧ v 1 = BitVec.ofNat 64 data.length ∧ Keeps giveKept v u ∧ Forward v)
      (start := mid) (src := d) (d := e) (data := data)
      (head := coreAMD64CacheGetCoinBase + 200#64) (done := coreAMD64CacheGetCoinBase + 218#64)
      pos round shown spellsMid gap place'.own place'.wrap ⟨q0, q12, q14, q1, kept, dfq⟩)
      fun w g last ⟨copy, spelled, held⟩ => ?_
    exact reached (finish w last copy spelled held.2.2.2.2.1 held.2.2.2.2.2)
  by_cases short : data.length ≤ 28
  · have at_ : e = r 2 + 8#64 := (place'.place.resolve_right fun h => absurd h.1 (by omega)).2
    rw [ite_eq_left short]
    x_run code' 218 200
    refine rest _ _ (by x_fact) (by x_fact) (by rw [at_]; x_fact)
      (by x_fact; exact add_sub_cancel_word _ _) (fun i mem => ?_) ?_
    · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using mem
      all_goals rfl
    · simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
        ite_eq_right (by decide : ¬(48 : Nat) = 1),
        ite_eq_right (by decide : ¬(48 : Nat) = 13)] using df
  · have at_ : readLE heap (r 2 + 8#64) 8 = e :=
      (place.place.resolve_left fun h => absurd h.1 short).2.2.1
    rw [ite_eq_right short]
    x_run code' 218 200
    refine rest _ _ (by x_fact) (by x_fact) (by x_fact)
      (by x_fact; exact add_sub_cancel_word _ _) (fun i mem => ?_) ?_
    · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using mem
      all_goals rfl
    · simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
        ite_eq_right (by decide : ¬(48 : Nat) = 1),
        ite_eq_right (by decide : ¬(48 : Nat) = 13),
        ite_eq_right (by decide : ¬(48 : Nat) = 14)] using df
end BtcLean.Impl.ISA.X86.Chain
