import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeTaprootMerkleRoot

  The function loops over the 32-byte hashes that follow the first 33 bytes
  of the control block. The compiler copies each hash inline.

  Checked claims:
  * A control block with up to 128 levels passes the tests of its length.
  * The result starts as a copy of the leaf hash.
  * Each pass calls ComputeTapbranchHash with the hash so far and the next
    hash of the path, and copies the new hash to the result.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Bip143 (fetch put32)
open Hasher
open scoped CoreTap SchnorrHash
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeTaprootMerkleRoot. -/
abbrev here : Word := coreAMD64ComputeTaprootMerkleRootBase

/-- ComputeTaprootMerkleRoot with its 88-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeTaprootMerkleRoot
  size := 4192

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeTaprootMerkleRoot m ∧
    UserSpan p.executable here coreAMD64ComputeTaprootMerkleRoot.size

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(40, guard), (56, g 3), (64, g 5), (72, g 12), (80, g 13)]

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs guard dst control leaf back : Word} {k : Nat} {rs : List (Word × Nat)} {t : State}

private theorem times : word (32 * k) = word k <<< 5 := by
  rw [word, word, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm, BitVec.ofNat_mul]
  rfl

private theorem size (small : k ≤ 128) : (word (33 + 32 * k)).toNat = 33 + 32 * k := by
  rw [word, BitVec.toNat_ofNat]
  omega

private theorem low (small : k ≤ 128) :
    (decide ((word (33 + 32 * k)).toNat < (32#64).toNat) ||
      word (33 + 32 * k) == 32#64) = false := by
  have lit : (32#64).toNat = 32 := by decide
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, size small, lit]
  refine ⟨by omega, fun eq => ?_⟩
  have := congrArg BitVec.toNat eq
  rw [size small, lit] at this
  omega

private theorem most (small : k ≤ 128) :
    (word (33 + 32 * k)).toNat < 4129 ∨ word (33 + 32 * k) = 4129#64 := by
  have le : 33 + 32 * k ≤ 4129 := by omega
  rw [size small]
  exact (Nat.lt_or_eq_of_le le).imp_right fun equal => by rw [equal, word]

private theorem high {x : Word} (h : x.toNat < 4129 ∨ x = 4129#64) :
    (!(decide (x.toNat < (4129#64).toNat) || x == 4129#64)) = false := by
  have lit : (4129#64).toNat = 4129 := by simp
  rw [lit]
  rcases h with h | h <;> simp [h]

private theorem rest : word (33 + 32 * k) + 18446744073709551583#64 = word (32 * k) := by
  rw [word, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem whole : (!BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (word (32 * k)) &&& 31#8))) == 0#64) = false := by
  rw [times]
  generalize word k = x
  bv_decide

/-- The prologue and the three tests of the length. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 88 8 sp) (top : r 4 = sp + 88#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8) (len : r 2 = word (33 + 32 * k))
    (small : k ≤ 128) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => t.pc = here + 66#64 ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.fsBase = fs ∧ t.regs 7 = r 7 ∧
      t.regs 6 = r 6 ∧ t.regs 1 = r 1 ∧ t.regs 2 = word (32 * k) ∧
      Changes (spots sp [(0, 88)]) m t.mem ∧
      Slots t.mem sp (saved r (readLE m (fs + 40#64) 8))) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  x86_steps 8 code ex room [top, StackReads.foreign away, len, low small, high (most small),
    rest, whole,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [calleeSaved, put_apply]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]

/-- The live registers before level `j` of the path. RBX is the address of
its hash and R13 is the end of the path. -/
def loop (g : Nat → Word) (sp dst control : Word) (k j : Nat) : Nat → Word
  | 3 => control + word (33 + 32 * j)
  | 5 => dst
  | 12 => sp
  | 13 => control + word (33 + 32 * k)
  | i => g i

/-- The leaf hash is copied to the result. A leaf without siblings is the
root. Otherwise the loop starts with the first hash of the path. -/
theorem headSite (text : Text p t.mem) (h : CallSite sp fs r (here + 66#64) t) (small : k ≤ 128)
    (a7 : t.regs 7 = dst) (a6 : t.regs 6 = control) (a1 : t.regs 1 = leaf)
    (a2 : t.regs 2 = word (32 * k)) (read : UserSpan p.readable leaf 32)
    (own : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u => u.mem = fetch t.mem dst leaf ∧
      if k = 0 then CallSite sp fs (put r 5 dst) (here + 165#64) u
      else CallSite sp fs (loop r sp dst control k 0) (here + 112#64) u) := by
  obtain ⟨pc, q, f, mem, seg⟩ := t
  obtain ⟨at_, top, kept, tls, df⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨code, ex⟩ := text
  have l0 : UserSpan p.readable leaf 16 := by simpa using read.field 0 16 (by decide)
  have l1 : UserSpan p.readable (leaf + 16#64) 16 := read.field 16 16 (by decide)
  have d0 : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have d1 : UserSpan p.writable (dst + 16#64) 16 := own.field 16 16 (by decide)
  have count : word (32 * k) >>> 5 = word k := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have le : word k ≤ 128#64 := by
    rw [BitVec.le_def, word, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans small
  have narrow : BitVec.zeroExtend 64 (BitVec.truncate 32 (word k)) = word k := by
    generalize word k = x at le ⊢
    bv_decide
  x86_steps 3 code ex code [a7, a6, a1, a2, count, narrow]
  by_cases zero : k = 0
  · subst zero
    have hit : (word 0 == 0#64) = true := by decide
    simp only [hit, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, ?_, rfl, df⟩
    have live := calleeSaved_all.mp kept
    simp [calleeSaved_all, put_apply, live]
  have miss : (word k == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  simp only [miss, zero, Bool.false_eq_true, ↓reduceIte]
  x86_block code 112
  have end_ : 0 + (control + ((BitVec.zeroExtend 64
      (BitVec.truncate 32 (0 + (word k + (0 + -1)))) <<< 5) + 65)) =
      control + word (33 + 32 * k) := by
    have shift : BitVec.zeroExtend 64 (BitVec.truncate 32 (0 + (word k + (0 + -1)))) <<< 5 =
        (word k <<< 5) - 32 := by
      have one : 1#64 ≤ word k := by
        rw [BitVec.le_def, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      generalize word k = x at le one ⊢
      bv_decide
    have sum : word (33 + 32 * k) = 33 + word (32 * k) := by
      rw [word, word, BitVec.ofNat_add]
      rfl
    rw [shift, ← times, sum]
    generalize word (32 * k) = x
    bv_decide
  have start : 0 + (control + (0 + 33)) = control + word (33 + 32 * 0) := by
    simp [word]
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, ?_, rfl, df⟩
  replace a6 : q 6 = control := a6
  exact calleeSaved_all.mpr ⟨(congrArg (fun x => 0 + (x + (0 + 33))) a6).trans start, rfl, top,
    (congrArg (fun x => 0 + (x + ((BitVec.zeroExtend 64
      (BitVec.truncate 32 (0 + (word k + (0 + -1)))) <<< 5) + 65))) a6).trans end_,
    kept 14 (by decide), kept 15 (by decide)⟩

/-- The hash so far and the next hash of the path are passed to
ComputeTapbranchHash. Its result goes to the frame. -/
theorem turnSite {j : Nat} (text : Text p t.mem) (room : StackRoom p 4104 88 8 sp)
    (h : CallSite sp fs (loop r sp dst control k j) (here + 112#64) t) :
    CheckedArrives p t (fun u =>
      Calling sp fs (loop r sp dst control k (j + 1)) t.mem coreAMD64ComputeTapbranchHashBase
        (here + 141#64) u ∧ u.regs 7 = sp ∧ u.regs 6 = dst ∧ u.regs 2 = 32#64 ∧
      u.regs 1 = control + word (33 + 32 * j) ∧ u.regs 8 = 32#64) := by
  obtain ⟨pc, q, f, mem, seg⟩ := t
  obtain ⟨at_, top, kept, tls, df⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨code, ex⟩ := text
  have next : q 3 + 32 = control + word (33 + 32 * (j + 1)) := by
    rw [kept 3 (by decide)]
    change control + word (33 + 32 * j) + word 32 = _
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
    rfl
  x86_block code
  rw [top, linkSlot_eq]
  refine ⟨by stack_access room, by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, ?_⟩,
    kept 12 (by decide), kept 5 (by decide), rfl, kept 3 (by decide), rfl⟩
  exact calleeSaved_all.mpr ⟨next, kept 5 (by decide), kept 12 (by decide), kept 13 (by decide),
    kept 14 (by decide), kept 15 (by decide)⟩

/-- The new hash is copied to the result. The loop ends after the last hash
of the path. Otherwise it goes on with the next one. -/
theorem copySite {j : Nat} (text : Text p t.mem) (room : StackRoom p 4104 88 8 sp)
    (h : CallSite sp fs (loop r sp dst control k (j + 1)) (here + 141#64) t) (small : k ≤ 128)
    (more : j < k) (own : UserSpan p.writable dst 32) (dest : Foreign routine p sp dst 32) :
    CheckedArrives p t (fun u => u.mem = fetch t.mem dst sp ∧
      CallSite sp fs (loop r sp dst control k (j + 1))
        (here + if j + 1 = k then 165#64 else 112#64) u) := by
  obtain ⟨pc, q, f, mem, seg⟩ := t
  obtain ⟨at_, top, kept, tls, df⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨code, ex⟩ := text
  have r3 : q 3 = control + word (33 + 32 * (j + 1)) := kept 3 (by decide)
  have r5 : q 5 = dst := kept 5 (by decide)
  have r13 : q 13 = control + word (33 + 32 * k) := kept 13 (by decide)
  have d0 : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have d1 : UserSpan p.writable (dst + 16#64) 16 := own.field 16 16 (by decide)
  have all := (dest.2.clear (os := [(0#64, 32)]) (by decide) (sp + 0#64, 32)
    (by simp [spots])).flip
  rw [BitVec.add_zero] at all
  have gap (o : Nat) (fit : o + 8 ≤ 32) (v w : Word) :
      readLE (storeLE 8 (storeLE 8 mem dst v) (dst + 8#64) w) (sp + BitVec.ofNat 64 o) 8 =
        readLE mem (sp + BitVec.ofNat 64 o) 8 := by
    have at_ := all.field o 8 fit
    have head : DisjointRead dst 8 (sp + BitVec.ofNat 64 o) 8 :=
      fun j hj => (by decide : 8 ≤ 32).trans (at_ j hj)
    rw [(at_.storeField 8 8 (by decide)).read_store, head.read_store]
  have g0 := gap 16 (by decide)
  have g1 := gap 24 (by decide)
  have test : (!control + word (33 + 32 * (j + 1)) == control + word (33 + 32 * k)) =
      !decide (j + 1 = k) := by
    by_cases last : j + 1 = k
    · simp [last]
    simp only [last, decide_false, Bool.not_false, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  x86_steps 3 code ex room [top, r3, r5, r13, g0, g1]
  rw [test]
  by_cases last : j + 1 = k
  · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, ?_, rfl, df⟩
    rw [last] at kept
    simpa [calleeSaved_all, put_apply] using kept
  · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, ?_, rfl, df⟩
    simpa [calleeSaved_all, put_apply] using kept

/-- With the guard intact the routine returns the result pointer to the
caller. -/
theorem finish (text : Text p t.mem) (h : CallSite sp fs g (here + 165#64) t)
    (room : StackRoom p 4104 88 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 88#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (to_ : g 5 = dst) (rest : g 14 = r 14 ∧ g 15 = r 15) :
    CheckedArrives p t (fun u => CallSite (sp + 96#64) fs r back u ∧ u.mem = t.mem ∧
      u.regs 0 = dst) := by
  obtain ⟨pc, q, f, mem, seg⟩ := t
  obtain ⟨at_, top, kept, eq, df⟩ := h
  dsimp only at *
  subst pc eq
  obtain ⟨code, ex⟩ := text
  have r5 : q 5 = dst := (kept 5 (by decide)).trans to_
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s40, s56, s64, s72, s80, -⟩ := held
  x86_steps 1 code ex room [top, s40, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s56, s64, s72, s80, link]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, user, ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, r5⟩
  exact ⟨rfl, rfl, rfl, rfl, (kept 14 (by decide)).trans rest.1,
    (kept 15 (by decide)).trans rest.2⟩

end BtcLean.Impl.ISA.X86.CoreTapRoot
