import BtcLean.Impl.ISA.Symbolic.CopyPieces
import BtcLean.Impl.ISA.X86.CoreShortHash.Program
import BtcLean.Impl.ISA.X86.InlineWords

/-!
  # The copy of the rest in Core's SHA-1 and RIPEMD-160 on x86-64

  `Write` keeps the last bytes of the input in the buffer. The copy of these 1
  to 63 bytes is inlined. The size is a 64-bit register.

  Checked claims:
  * `leads_tail_copy`: the code behind the copy starts with the bytes of the
    source at the destination.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open InlineWords
open Wide

variable {h : ShortHash} {p : Permissions} {lib : Library} {m heap : Memory} {u v : Nat → Word}
  {g : Flags} {fs : Word} {x : Nat} {post : State → Prop} {S : Nat → Prop} {d n : Nat}

/-- What the copy needs. RAX has the size, RBX the source and RDX the
destination. -/
structure TailCall (p : Permissions) (x : Nat) (u : Nat → Word) : Prop where
  /-- There is something to copy. -/
  some : 0 < x
  /-- It is less than a block. -/
  few : x < 64
  /-- The size. -/
  size : u 0 = BitVec.ofNat 64 x
  /-- The source can be read. -/
  source : Shown (reads p) 1 (u 3, x)
  /-- The destination can be used. -/
  target : Owned (reads p) (writes p) 1 (u 2, x)
  /-- The source is elsewhere. -/
  gap : Apart (u 2, x) (u 3, x)

/-- The rest of the function behind the copy, for every state that the copy
can leave behind. -/
def Stored (h : ShortHash) (p : Permissions) (lib : Library) (fs : Word) (m : Memory)
    (u : Nat → Word) (x : Nat) (post : State → Prop) : Prop :=
  ∀ q g heap, Program h p fs heap → Keeps [0, 4, 5, 12, 13, 14, 15] q u → Forward q →
    Partly m heap (u 2) (u 3) x (fun _ => True) →
    Leads p lib ⟨Service.write.base h + 197#64, q, g, heap, fs⟩ post

/-- A word of the source. -/
private theorem TailCall.from (call : TailCall p x u) (i w : Nat) {a : Word}
    (ha : a = u 3 + BitVec.ofNat 64 i) (fit : i + w ≤ x) : Shown (reads p) 1 (a, w) := by
  subst ha
  exact ⟨Nat.mod_one _, call.source.read.field i w fit⟩

/-- A word of the destination. -/
private theorem TailCall.into (call : TailCall p x u) (i w : Nat) {a : Word}
    (ha : a = u 2 + BitVec.ofNat 64 i) (fit : i + w ≤ x) :
    Owned (reads p) (writes p) 1 (a, w) := by
  subst ha
  exact ⟨⟨Nat.mod_one _, call.target.read.field i w fit⟩, call.target.write.field i w fit⟩

private theorem step (j d : Nat) (y : Word) :
    y + (BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * j)) = y + BitVec.ofNat 64 (d + 8 * j) := by
  rw [BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The aligned words between the first and the last one. -/
private theorem middle (call : TailCall p x u) (fit : d + 8 * n ≤ x)
    (next : Stored h p lib fs m u x post) (all : ∀ i < x, S i ∨ d ≤ i ∧ i < d + 8 * n) :
    ∀ (left j : Nat) (v : Nat → Word) (g : Flags) (heap : Memory), left + j = n → j < n →
      Program h p fs heap → Forward v → Keeps [0, 4, 5, 12, 13, 14, 15] v u →
      v 1 = BitVec.ofNat 64 (8 * j) → v 2 = BitVec.ofNat 64 (8 * n) →
      v 6 = u 2 + BitVec.ofNat 64 d → v 3 = u 3 + BitVec.ofNat 64 d →
      Partly m heap (u 2) (u 3) x (fun i => S i ∨ d ≤ i ∧ i < d + 8 * j) →
      Leads p lib ⟨Service.write.base h + 257#64, v, g, heap, fs⟩ post := by
  intro left
  have few := call.few
  induction left with
  | zero => omega
  | succ left ih =>
    intro j v g heap last more prog df kept v1 v2 v6 v3 part
    have code := prog.methods .write
    have at_ (y : Word) := step j d y
    have one := call.from (d + 8 * j) 8 (at_ _) (by omega)
    have two := call.into (d + 8 * j) 8 (at_ _) (by omega)
    have same := part.changes.read (clear_cons (n := 8) (a := u 3 + (BitVec.ofNat 64 d +
      BitVec.ofNat 64 (8 * j))) (apart_parts call.gap .refl (by
        rw [at_]; exact part_of .add .base (by bv_omega))) clear_nil)
    have now := (part.step (w := 8) (j := d + 8 * j) (at_ _) (at_ _) (by omega) (by omega)
      (by decide) (v := readLE m (u 3 + (BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * j))) 8) rfl).mono
      (T := fun i => S i ∨ d ≤ i ∧ i < d + 8 * (j + 1)) fun i lt t => by
        rcases t with old | new
        · exact .inl (.inl old)
        · by_cases before : i < d + 8 * j
          · exact .inl (.inr ⟨new.1, before⟩)
          · exact .inr (by omega)
    have up : BitVec.ofNat 64 (8 * j) + 8#64 = BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_add, BitVec.ofNat_add]
    have size (i : Nat) (le : i ≤ n) : (BitVec.ofNat 64 (8 * i)).toNat = 8 * i := by
      rw [BitVec.toNat_ofNat]
      omega
    cases h <;>
    · simp only [Stored, image, Service.base] at code next ih ⊢
      x_run code 257 197
      simp only [up, size _ more, size _ le_rfl]
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine ih (j + 1) _ _ _ (by omega) (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ now
        · x_fact
        · x_keeps
        all_goals x_fact
      · obtain rfl : j + 1 = n := by omega
        x_run code 197
        refine next _ _ _ ‹_› ?_ ?_ (now.mono fun i lt _ => all i lt)
        · x_keeps
        · x_fact

/-- The address of the last word. -/
private theorem ending (y : Word) {w : Nat} (big : w ≤ x) :
    y + (BitVec.ofNat 64 x + (0#64 - BitVec.ofNat 64 w)) = y + BitVec.ofNat 64 (x - w) := by
  bv_omega

private theorem mask64 (y : Word) :
    y &&& 18446744073709551608#64 = BitVec.ofNat 64 (8 * (y.toNat / 8)) := by
  have : y &&& 18446744073709551608#64 = (y >>> 3) <<< 3 := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The code behind the copy starts with the bytes of the source at the
destination. -/
theorem leads_tail_copy (prog : Program h p fs m) (df : Forward u) (call : TailCall p x u)
    (next : Stored h p lib fs m u x post) :
    Leads p lib ⟨Service.write.base h + 165#64, u, g, m, fs⟩ post := by
  have code := prog.methods .write
  have u0 := call.size
  have some := call.some
  have few := call.few
  have gap := call.gap
  have start : Partly m m (u 2) (u 3) x fun _ => False := .start
  have small : x < 2 ^ 64 := by omega
  have size : (BitVec.ofNat 64 x).toNat = x := by
    rw [BitVec.toNat_ofNat]
    omega
  have loop {d n S} := middle (lib := lib) (post := post) (h := h) (m := m) (fs := fs) (d := d)
    (n := n) (S := S) call
  cases h <;>
  · simp only [Stored, image, Service.base] at code next loop ⊢
    x_run code
    simp only [size]
    refine leads_branch (fun h => ?_) fun h => ?_
    · have head := call.from 0 8 (BitVec.add_zero _).symm (by omega)
      have head' := call.into 0 8 (BitVec.add_zero _).symm (by omega)
      have tail := call.from _ 8 (ending (u 3) h) (by omega)
      have tail' := call.into _ 8 (ending (u 2) h) (by omega)
      have done := (start.step (w := 8) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
        (by omega) small (by decide) rfl).step (w := 8) (ending (u 2) h) (ending (u 3) h)
        (by omega) small (by decide) rfl
      x_run code 197
      obtain ⟨d, low, high, at_⟩ := aligned (u 2)
      have back : u 2 - (u 2 + BitVec.ofNat 64 d) = 0#64 - BitVec.ofNat 64 d := by bv_omega
      have forth : u 3 - (0#64 - BitVec.ofNat 64 d) = u 3 + BitVec.ofNat 64 d := by bv_omega
      have rest : (0#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 x).toNat = x - d := by bv_omega
      simp only [at_, back, forth, mask64, rest]
      obtain ⟨n, hn⟩ : ∃ n, (x - d) / 8 = n := ⟨_, rfl⟩
      have size : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
        rw [BitVec.toNat_ofNat]
        omega
      simp only [hn, size]
      refine leads_branch (fun h' => ?_) fun h' => ?_
      · refine next _ _ _ ‹_› ?_ ?_ (done.mono fun i lt _ => ?_)
        · x_keeps
        · x_fact
        · omega
      · x_run code 257
        simp only [mask64, size, Nat.mul_div_cancel_left n (show 0 < 8 by decide)]
        refine loop (d := d) (n := n) (by omega) next (S := fun i =>
          (False ∨ 0 ≤ i ∧ i < 0 + 8) ∨ x - 8 ≤ i ∧ i < x - 8 + 8)
          (fun i lt => by omega) n 0 _ _ _ rfl (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_
          (done.mono fun i lt t => ?_)
        · x_fact
        · x_keeps
        · x_fact
        · x_fact
        · x_fact
        · x_fact
        · rcases t with old | none
          · exact old
          · omega
    · have less : x < 8 := by omega
      have low : (BitVec.ofNat 64 x).setWidth 8 = BitVec.ofNat 8 x := by bv_omega
      x_run code
      refine leads_branch (fun h' => ?_) fun h' => ?_
      · have less' : x < 4 := by
          by_contra no
          have : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> exact absurd (show _ = _ from h') (by decide)
        x_run code 197
        refine leads_branch (fun h => absurd (congrArg BitVec.toNat h) (by
          rw [size]; exact some.ne')) fun h => ?_
        have head := call.from 0 1 (BitVec.add_zero _).symm (by omega)
        have head' := call.into 0 1 (BitVec.add_zero _).symm (by omega)
        have done := start.step (w := 1) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
          (by omega) small (by decide) rfl
        x_run code 197
        refine leads_branch (fun h'' => ?_) fun h'' => ?_
        · have one : x < 2 := by
            by_contra no
            have : x = 2 ∨ x = 3 := by omega
            rcases this with rfl | rfl <;> exact absurd h'' (by decide)
          refine next _ _ _ ‹_› ?_ ?_ (done.mono fun i lt _ => .inr ?_)
          · x_keeps
          · x_fact
          · omega
        · have two : 2 ≤ x := by
            by_contra no
            have : x = 0 ∨ x = 1 := by omega
            rcases this with rfl | rfl <;> exact h'' (by decide)
          have tail := call.from _ 2 (ending (u 3) two) (by omega)
          have tail' := call.into _ 2 (ending (u 2) two) (by omega)
          x_run code 197
          refine next _ _ _ ‹_› ?_ ?_ ((done.step (w := 2) (ending (u 2) two)
            (ending (u 3) two) (by omega) small (by decide) rfl).mono fun i lt _ => ?_)
          · x_keeps
          · x_fact
          · omega
      · have four : 4 ≤ x := by
          by_contra no
          have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> exact absurd h' (by decide)
        have head := call.from 0 4 (BitVec.add_zero _).symm (by omega)
        have head' := call.into 0 4 (BitVec.add_zero _).symm (by omega)
        have tail := call.from _ 4 (ending (u 3) four) (by omega)
        have tail' := call.into _ 4 (ending (u 2) four) (by omega)
        have done := start.step (w := 4) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
          (by omega) small (by decide) rfl
        x_run code 197
        refine next _ _ _ ‹_› ?_ ?_ ((done.step (w := 4) (ending (u 2) four)
          (ending (u 3) four) (by omega) small (by decide) rfl).mono fun i lt _ => ?_)
        · x_keeps
        · x_fact
        · omega

end BtcLean.Impl.ISA.X86.CoreShortHash
