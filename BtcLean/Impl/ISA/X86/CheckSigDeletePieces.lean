import BtcLean.Impl.ISA.X86.CheckSigDeleteReserve
import BtcLean.Impl.ISA.X86.PieceTactic

/-!
  # Moving a deletion result to the heap on x86-64

  When the inline result is full, its bytes move to a new block. Below
  eight bytes the compiled copy has a separate shape for each length.
  Longer results move by whole words, and the first store is the last word.

  Checked claims:
  * The block receives every byte of the inline result.
  * Only the start of the block changes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r q : Nat → Word} {f : Flags}
  {sp fs obj a : Word} {n k c : Nat}

/-- From the return of malloc every byte of the object reaches the block. -/
private def Moved (p : Permissions) (m : Memory) (r : Nat → Word) (f : Flags) (fs obj a : Word)
    (k n c : Nat) : Prop :=
  CheckedArrives p ⟨delete + 698, r, f, m, fs⟩ (fun t => t.pc = delete + 759 ∧ t.fsBase = fs ∧
    (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.regs 2 = a ∧ t.regs 0 = word k ∧
    t.regs 1 = word c ∧ t.regs 10 = word n ∧ PieceCopy m t.mem a obj k fun _ => True)

/-- The conditions for the copy. -/
private structure Ready (p : Permissions) (m : Memory) (r : Nat → Word) (sp obj a : Word)
    (k n c : Nat) : Prop where
  code : Linked p m
  top : r 4 = sp
  block : r 0 = a
  source : sp + 80#64 = obj
  want : readLE m sp 4 = word c
  many : readLE m (sp + 32#64) 4 = word n
  length : readLE m (sp + 8#64) 4 = word k
  lowc : c < 2 ^ 32
  lown : n < 2 ^ 32
  nonzero : a ≠ 0
  read : UserSpan p.readable obj k
  stack : UserSpan p.readable sp 80
  write : UserSpan p.writable a k
  apart : DisjointRead a k obj k
  off : DisjointRead a k (sp + 8#64) 4

/-- The spilled length survives the copy. -/
private theorem spilled {heap : Memory} {v : Word} {w : Nat} (off : DisjointRead a k (sp + 8#64) 4)
    (o : Word) (fit : o.toNat + w ≤ k) :
    readLE (storeLE w heap (a + o) v) (sp + 8#64) 4 = readLE heap (sp + 8#64) 4 := by
  have := off.storeField o.toNat w fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this.read_store heap v

/-- So it does after a store at the start. -/
private theorem spilledTop {heap : Memory} {v : Word} {w : Nat}
    (off : DisjointRead a k (sp + 8#64) 4) (fit : w ≤ k) :
    readLE (storeLE w heap a v) (sp + 8#64) 4 = readLE heap (sp + 8#64) 4 := by
  simpa using spilled (heap := heap) (v := v) off 0 (by simpa using fit)

/-- Run the copy for one constant length. -/
local macro "run_copy" : tactic => `(tactic| (
  intro ⟨code, top, block, source, want, many, length, lowc, lown, nonzero, read, stack, write,
    apart, off⟩
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have lowc := Counts.low lowc
  have lown := Counts.low lown
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] at lowc lown
  have at80 (o : Word) : sp + (80#64 + o) = obj + o := by rw [← BitVec.add_assoc, source]
  unfold Moved
  simp only [word, BitVec.reduceOfNat] at length
  repeat first
    | refine ⟨?_, _, .refl, ?pc, ?_, ?_, ?_⟩
      case pc => with_reducible rfl
      · dsimp only; decide
      · rfl
      · simp [calleeSaved, put_apply]
      · exact ⟨rfl, rfl, by simp [put_apply], by simp [put_apply], by piece_moves apart⟩
    | (x86_block code 759
       simp (disch := decide) only [top, block, live, source, at80, want, many, length, lowc, lown,
        spilled off, spilledTop off,
        BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceToNat, Nat.reduceLT,
        BitVec.reduceAnd, BitVec.reduceNeg, BitVec.reduceBEq, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, BitVec.reduceOfInt,
        BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.add_zero, decide_true, decide_false,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, readLE_half]
       repeat first
        | with_reducible refine piece_next code ex write _ (by decide) fun code => ?_
        | with_reducible refine piece_first code ex write (by decide) fun code => ?_
        | with_reducible refine And.intro (UserSpan.at_ read _ _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.head read _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.at_ stack _ _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.head stack _ (by decide)) ?_)))

private theorem moved2 (lt : k < 2) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved4 (le : 2 ≤ k) (lt : k < 4) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved6 (le : 4 ≤ k) (lt : k < 6) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved8 (le : 6 ≤ k) (lt : k < 8) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

/-- The registers during the copy of eight or more bytes. -/
private structure Wide (r q : Nat → Word) (obj a : Word) (k n c : Nat) : Prop where
  source : r 11 = obj
  dest : r 2 = a
  length : r 0 = word k
  want : r 1 = word c
  many : r 10 = word n
  kept : ∀ j ∈ 4 :: calleeSaved, r j = q j

/-- The end of the part that whole words cover. -/
private theorem wide_end (lt : k < 29) :
    word k &&& 18446744073709551608#64 = word (8 * (k / 8)) := by
  interval_cases k <;> decide

/-- The last eight bytes are copied first. -/
private theorem wideFirst (room : StackRoom p 4112 192 0 sp) (le : 8 ≤ k) (lt : k < 29)
    (ready : Ready p m r sp obj a k n c) :
    CheckedArrives p ⟨delete + 698, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧
      Wide t.regs r obj a k n c ∧ PieceCopy m t.mem a obj k (fun j => k - 8 ≤ j) ∧
      (k = 8 ∧ t.pc = delete + 759 ∨
        8 < k ∧ t.pc = delete + 1189 ∧ t.regs 6 = word 0 ∧
          t.regs 7 = word (8 * ((k - 1) / 8)))) := by
  obtain ⟨code, top, block, source, want, many, length, lowc, lown, nonzero, read, stack, write,
    apart, off⟩ := ready
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have lowc := Counts.low lowc
  have lown := Counts.low lown
  have low := Counts.low (n := k) (by omega)
  have low1 := Counts.low (n := k - 1) (by omega)
  have value := Counts.value (n := k) (by omega)
  have value1 := Counts.value (n := k - 1) (by omega)
  have pred : word k + 18446744073709551615#64 = word (k - 1) := by
    interval_cases k <;> decide
  have back : word k + 18446744073709551608#64 = word (k - 8) := by
    interval_cases k <;> decide
  have low8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := by decide
  have wide : decide (k < (8#64).toNat) = false := by simpa using le
  have field := off.storeField (k - 8) 8 (by omega)
  x86_steps 3 code ex room [top, source, block, live, want, many, length, lowc, lown, low,
    value, low8, wide, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  rw [back, pred, low1]
  refine ⟨read.field (k - 8) 8 (by omega), store_next code ex (write.field (k - 8) 8 (by omega))
    fun code => ?_⟩
  have copied : PieceCopy m (storeLE 8 m (a + word (k - 8)) (readLE m (obj + word (k - 8)) 8)) a
      obj k (fun j => False ∨ k - 8 ≤ j ∧ j < k - 8 + 8) :=
    PieceCopy.start.move apart (by decide) (by omega) (by omega)
  have copied : PieceCopy m (storeLE 8 m (a + word (k - 8)) (readLE m (obj + word (k - 8)) 8)) a
      obj k (fun j => k - 8 ≤ j) := ⟨copied.changes, fun j lt some => copied.bytes j lt (by omega)⟩
  x86_steps 1 code ex room [pred, low1, low8, value1] 759
  by_cases one : k = 8
  · have few : decide (k - 1 < (8#64).toNat) = true := by simp [one]
    simp only [few, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply]⟩, copied, .inl ⟨one, rfl⟩⟩
  · have few : decide (k - 1 < (8#64).toNat) = false := by simp; omega
    simp only [few, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [wide_end (show k - 1 < 29 by omega)] 1189
    refine ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply]⟩, copied,
      .inr ⟨by omega, rfl, ?_, ?_⟩⟩
    · dsimp only
      rw [put_apply, ite_eq_left rfl]
      decide
    · dsimp only
      rw [put_apply, ite_eq_right (by decide), put_apply, ite_eq_left rfl]
      exact Counts.low (by omega)

/-- One whole word is copied. -/
private theorem wideStep {heap : Memory} {i lim : Nat} (code : Linked p heap)
    (reg : Wide r q obj a k n c) (at_ : r 6 = word i) (stop : r 7 = word lim)
    (copied : PieceCopy m heap a obj k (fun j => j < i ∨ k - 8 ≤ j)) (fit : i + 8 ≤ lim)
    (within : lim ≤ k) (lt : k < 29) (read : UserSpan p.readable obj k)
    (write : UserSpan p.writable a k) (apart : DisjointRead a k obj k) :
    CheckedArrives p ⟨delete + 1189, r, f, heap, fs⟩ (fun t => t.fsBase = fs ∧
      Wide t.regs q obj a k n c ∧ PieceCopy m t.mem a obj k (fun j => j < i + 8 ∨ k - 8 ≤ j) ∧
      t.regs 6 = word (i + 8) ∧ t.regs 7 = word lim ∧
      t.pc = if i + 8 < lim then delete + 1189 else delete + 759) := by
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨source, dest, length, want, many, kept⟩ := reg
  have low := Counts.low (n := i) (by omega)
  have low8 := Counts.low (n := i + 8) (by omega)
  have lowl := Counts.low (n := lim) (by omega)
  have value8 := Counts.value (n := i + 8) (by omega)
  have valuel := Counts.value (n := lim) (by omega)
  have next : word i + 8#64 = word (i + 8) := Counts.add i 8
  x86_block code
  x86_norm [source, dest, at_, low, low8, next]
  refine ⟨read.field i 8 (by omega), store_next code ex (write.field i 8 (by omega))
    fun code => ?_⟩
  x86_block code
  x86_norm [stop, lowl, low8, value8, valuel]
  have move := copied.move apart (w := 8) (o := i) (by decide) (by omega) (by omega)
  have move : PieceCopy m (storeLE 8 heap (a + word i) (readLE heap (obj + word i) 8)) a obj k
      (fun j => j < i + 8 ∨ k - 8 ≤ j) :=
    ⟨move.changes, fun j lt some => move.bytes j lt (by omega)⟩
  have regs : Wide (put (put (put r 8 (word i)) 6 (word (i + 8))) 9 (readLE heap (obj + word i) 8))
      q obj a k n c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simpa [calleeSaved, put_apply] using kept⟩ <;>
      simp [put_apply, *]
  by_cases more : i + 8 < lim
  · simp only [more, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, regs, move, by simp [put_apply],
      by simp [put_apply, stop], rfl⟩
  · simp only [more, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_block code 759
    exact ⟨by dsimp only; decide, _, .refl, rfl, regs, move, by simp [put_apply],
      by simp [put_apply, stop], rfl⟩

/-- Eight or more bytes are moved by whole words. -/
private theorem wide (room : StackRoom p 4112 192 0 sp) (le : 8 ≤ k) (lt : k < 29)
    (ready : Ready p m r sp obj a k n c) : Moved p m r f fs obj a k n c := by
  have linked := ready.code
  have read := ready.read
  have write := ready.write
  have apart := ready.apart
  obtain ⟨user, t, path, tls, regs, copied, ⟨rfl, pc⟩ | ⟨more, pc, at_, stop⟩⟩ :=
    wideFirst (f := f) (fs := fs) room le lt ready
  · exact ⟨user, t, path, pc, tls, regs.kept, regs.dest, regs.length, regs.want, regs.many,
      copied.all (by omega)⟩
  suffices ∀ d i t, i + 8 * d = 8 * ((k - 1) / 8) → 0 < d → t.pc = delete + 1189 →
      t.fsBase = fs → Wide t.regs r obj a k n c → t.regs 6 = word i →
      t.regs 7 = word (8 * ((k - 1) / 8)) →
      PieceCopy m t.mem a obj k (fun j => j < i ∨ k - 8 ≤ j) →
      ∃ v, CheckedTrace p t v ∧ v.pc = delete + 759 ∧ v.fsBase = fs ∧ Wide v.regs r obj a k n c ∧
        PieceCopy m v.mem a obj k fun _ => True by
    obtain ⟨v, path2, pc, tls, regs, copied⟩ := this ((k - 1) / 8) 0 t (by omega) (by omega) pc
      tls regs at_ stop ⟨copied.changes, fun j lt some => copied.bytes j lt (by omega)⟩
    exact ⟨user, v, path.trans path2, pc, tls, regs.kept, regs.dest, regs.length, regs.want,
      regs.many, copied⟩
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i t total _ pc tls regs at_ stop copied
    have code := linked.changes copied.changes fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact write
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
    dsimp only at *
    subst pc tls
    obtain ⟨-, v, path, tls, regs, copied, at_, stop, pc⟩ := wideStep (f := f0) (fs := fs0) code
      regs at_ stop copied (by omega) (by omega) lt read write apart
    by_cases last : d = 0
    · rw [ite_eq_right (by omega)] at pc
      exact ⟨v, path, pc, tls, regs, copied.all (by omega)⟩
    · rw [ite_eq_left (by omega)] at pc
      obtain ⟨w, path2, rest⟩ := ih (i + 8) v (by omega) (by omega) pc tls regs at_ stop copied
      exact ⟨w, path.trans path2, rest⟩

/-- After malloc the inline result moves to the new block. -/
theorem deletePieces (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (block : r 0 = a) (want : readLE m sp 4 = word c) (many : readLE m (sp + 32#64) 4 = word n)
    (length : readLE m (sp + 8#64) 4 = word k) (short : k ≤ 28) (lowc : c < 2 ^ 32)
    (lown : n < 2 ^ 32) (nonzero : a ≠ 0) (write : UserSpan p.writable a k)
    (apart : DisjointRead a k (sp + 80#64) k) (off : DisjointRead a k (sp + 8#64) 4) :
    CheckedArrives p ⟨delete + 698, r, f, m, fs⟩ (fun t => t.pc = delete + 759 ∧ t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.regs 2 = a ∧ t.regs 0 = word k ∧
      t.regs 1 = word c ∧ t.regs 10 = word n ∧
      PieceCopy m t.mem a (sp + 80#64) k fun _ => True) := by
  have ready : Ready p m r sp (sp + 80#64) a k n c :=
    ⟨linked, top, block, rfl, want, many, length, lowc, lown, nonzero,
      (room.load 80#64 32 (by decide)).head k (by omega), room.loadTop 80 (by decide), write, apart,
      off⟩
  by_cases h2 : k < 2
  · exact moved2 h2 ready
  by_cases h4 : k < 4
  · exact moved4 (by omega) h4 ready
  by_cases h6 : k < 6
  · exact moved6 (by omega) h6 ready
  by_cases h8 : k < 8
  · exact moved8 (by omega) h8 ready
  exact wide room (by omega) (by omega) ready

end BtcLean.Impl.ISA.X86.CheckSig
