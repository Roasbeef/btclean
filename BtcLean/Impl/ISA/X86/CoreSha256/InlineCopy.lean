import BtcLean.Impl.ISA.Symbolic.CopyPieces
import BtcLean.Impl.ISA.X86.CoreSha256.Program

/-!
  # The inlined copy in Core's CSHA256::Write on x86-64

  The compiler replaced one call of `memcpy` in `Write` by loads and stores. A
  copy of 8 to 63 bytes moves the first and the last word and then the aligned
  words between them. A shorter copy moves two words of 4 bytes, or a byte and
  a word of 2 bytes.

  Checked claims:
  * `leads_copy_block`: the code behind the copy starts with the bytes of the
    source at the destination.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {u v : Nat → Word} {g : Flags}
  {fs : Word} {x : BitVec 32} {post : State → Prop} {S : Nat → Prop} {d n : Nat}

/-- What the copy needs. ECX has the size, RBX the source and RDX the
destination. RBP points to the hash object, whose count is loaded again. -/
structure CopyCall (p : Permissions) (x : BitVec 32) (u : Nat → Word) : Prop where
  /-- There is something to copy. -/
  some : 0 < x.toNat
  /-- It is less than a block. -/
  few : x.toNat < 64
  /-- The size. -/
  size : u 1 = x.setWidth 64
  /-- The source can be read. -/
  source : Shown (reads p) 1 (u 3, x.toNat)
  /-- The destination can be used. -/
  target : Owned (reads p) (writes p) 1 (u 2, x.toNat)
  /-- So can the count. -/
  count : Shown (reads p) 1 (u 5 + 96#64, 8)
  /-- The source is elsewhere. -/
  gap : Apart (u 2, x.toNat) (u 3, x.toNat)
  /-- So is the count. -/
  away : Apart (u 2, x.toNat) (u 5 + 96#64, 8)

/-- The rest of the function behind the copy, for every state that the copy
can leave behind. -/
def Behind (p : Permissions) (lib : Library) (fs : Word) (m : Memory) (u : Nat → Word)
    (x : BitVec 32) (post : State → Prop) : Prop :=
  ∀ q g heap, Program p fs heap → Keeps [1, 3, 4, 5, 6, 12, 13, 14, 15] q u → Forward q →
    q 0 = readLE m (u 5 + 96#64) 8 → Partly m heap (u 2) (u 3) x.toNat (fun _ => True) →
    Leads p lib ⟨coreAMD64Sha256WriteBase + 256#64, q, g, heap, fs⟩ post

/-- A word of the source. -/
private theorem CopyCall.from (h : CopyCall p x u) (i w : Nat) {a : Word}
    (ha : a = u 3 + BitVec.ofNat 64 i) (fit : i + w ≤ x.toNat) : Shown (reads p) 1 (a, w) := by
  subst ha
  exact ⟨Nat.mod_one _, h.source.read.field i w fit⟩

/-- A word of the destination. -/
private theorem CopyCall.into (h : CopyCall p x u) (i w : Nat) {a : Word}
    (ha : a = u 2 + BitVec.ofNat 64 i) (fit : i + w ≤ x.toNat) :
    Owned (reads p) (writes p) 1 (a, w) := by
  subst ha
  exact ⟨⟨Nat.mod_one _, h.target.read.field i w fit⟩, h.target.write.field i w fit⟩

set_option maxRecDepth 65536 in
/-- The count is loaded again. -/
private theorem reload (call : CopyCall p x u) (prog : Program p fs heap) (df : Forward v)
    (kept : Keeps [1, 3, 4, 5, 6, 12, 13, 14, 15] v u)
    (done : Partly m heap (u 2) (u 3) x.toNat fun _ => True) (next : Behind p lib fs m u x post) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 363#64, v, g, heap, fs⟩ post := by
  have code := prog.methods .write
  have count := call.count
  have same : readLE heap (u 5 + 96#64) 8 = readLE m (u 5 + 96#64) 8 :=
    done.changes.read (clear_cons call.away clear_nil)
  have v5 : v 5 = u 5 := kept 5 (by decide)
  x_run code 256
  refine next _ _ _ ‹_› ?_ ?_ (put_hit _ _ _) done
  · x_keeps
  · x_fact

private theorem counter (j d : Nat) (y : Word) (few : 8 * j < 2 ^ 32) :
    y + (BitVec.ofNat 64 d + (BitVec.ofNat 32 (8 * j)).setWidth 64) =
      y + BitVec.ofNat 64 (d + 8 * j) := by
  have : (BitVec.ofNat 32 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

set_option maxRecDepth 65536 in
/-- The aligned words between the first and the last one. -/
private theorem middle (call : CopyCall p x u) (fit : d + 8 * n ≤ x.toNat)
    (next : Behind p lib fs m u x post) (all : ∀ i < x.toNat, S i ∨ d ≤ i ∧ i < d + 8 * n) :
    ∀ (left j : Nat) (v : Nat → Word) (g : Flags) (heap : Memory), left + j = n → j < n →
      Program p fs heap → Forward v → Keeps [1, 3, 4, 5, 6, 12, 13, 14, 15] v u →
      v 0 = (BitVec.ofNat 32 (8 * j)).setWidth 64 →
      v 2 = (BitVec.ofNat 32 (8 * n)).setWidth 64 → v 8 = u 2 + BitVec.ofNat 64 d →
      v 10 = u 3 + BitVec.ofNat 64 d →
      Partly m heap (u 2) (u 3) x.toNat (fun i => S i ∨ d ≤ i ∧ i < d + 8 * j) →
      Leads p lib ⟨coreAMD64Sha256WriteBase + 346#64, v, g, heap, fs⟩ post := by
  intro left
  have few := call.few
  induction left with
  | zero => omega
  | succ left ih =>
    intro j v g heap last more prog df kept v0 v2 v8 v10 part
    have code := prog.methods .write
    have at_ (y : Word) := counter j d y (by omega)
    have one := call.from (d + 8 * j) 8 (at_ _) (by omega)
    have two := call.into (d + 8 * j) 8 (at_ _) (by omega)
    have same := part.changes.read (clear_cons (n := 8) (a := u 3 + (BitVec.ofNat 64 d +
      (BitVec.ofNat 32 (8 * j)).setWidth 64)) (apart_parts call.gap .refl (by
        rw [at_]; exact part_of .add .base (by bv_omega))) clear_nil)
    have now := (part.step (w := 8) (j := d + 8 * j) (at_ _) (at_ _) (by omega) (by omega)
      (by decide) (v := readLE m (u 3 + (BitVec.ofNat 64 d +
        (BitVec.ofNat 32 (8 * j)).setWidth 64)) 8) rfl).mono
      (T := fun i => S i ∨ d ≤ i ∧ i < d + 8 * (j + 1)) fun i lt t => by
        rcases t with old | new
        · exact .inl (.inl old)
        · by_cases before : i < d + 8 * j
          · exact .inl (.inr ⟨new.1, before⟩)
          · exact .inr (by omega)
    have up : BitVec.ofNat 32 (8 * j) + 8#32 = BitVec.ofNat 32 (8 * (j + 1)) := by
      rw [Nat.mul_add, BitVec.ofNat_add]
    have size (i : Nat) (le : i ≤ n) : (BitVec.ofNat 32 (8 * i)).toNat = 8 * i := by
      rw [BitVec.toNat_ofNat]
      omega
    x_run code 346 363
    simp only [up, size _ more, size _ le_rfl]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine ih (j + 1) _ _ _ (by omega) (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ now
      · x_fact
      · x_keeps
      all_goals x_fact
    · obtain rfl : j + 1 = n := by omega
      refine reload call ‹_› ?_ ?_ (now.mono fun i lt _ => all i lt) next
      · x_fact
      · x_keeps

private theorem behind (y : Word) {w : Nat} (big : w ≤ x.toNat) :
    y + (x.setWidth 64 + (0#64 - BitVec.ofNat 64 w)) = y + BitVec.ofNat 64 (x.toNat - w) := by
  have := x.isLt
  bv_omega

private theorem mask (y : BitVec 32) :
    y &&& 4294967288#32 = BitVec.ofNat 32 (8 * (y.toNat / 8)) := by
  have : y &&& 4294967288#32 = (y >>> 3) <<< 3 := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The aligned address in the first eight bytes behind the start. -/
private theorem aligned (y : Word) : ∃ d, 1 ≤ d ∧ d ≤ 8 ∧
    y + 8#64 &&& 18446744073709551608#64 = y + BitVec.ofNat 64 d := by
  have low : 1#64 ≤ (y + 8#64 &&& 18446744073709551608#64) - y := by bv_decide
  have high : (y + 8#64 &&& 18446744073709551608#64) - y ≤ 8#64 := by bv_decide
  refine ⟨((y + 8#64 &&& 18446744073709551608#64) - y).toNat, low, high, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_comm y (_ - y), BitVec.sub_add_cancel]

set_option maxRecDepth 65536 in
/-- The code behind the copy starts with the bytes of the source at the
destination. -/
theorem leads_copy_block (prog : Program p fs m) (df : Forward u) (call : CopyCall p x u)
    (next : Behind p lib fs m u x post) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 208#64, u, g, m, fs⟩ post := by
  have code := prog.methods .write
  have u1 := call.size
  have some := call.some
  have few := call.few
  obtain ⟨-, -, -, -, -, count, gap, away⟩ := id call
  have start : Partly m m (u 2) (u 3) x.toNat fun _ => False := .start
  have small : x.toNat < 2 ^ 64 := by omega
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · have head := call.from 0 8 (BitVec.add_zero _).symm (by omega)
    have head' := call.into 0 8 (BitVec.add_zero _).symm (by omega)
    have tail := call.from _ 8 (behind (u 3) h) (by omega)
    have tail' := call.into _ 8 (behind (u 2) h) (by omega)
    have done := (start.step (w := 8) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
      (by omega) small (by decide) rfl).step (w := 8) (behind (u 2) h) (behind (u 3) h) (by omega)
      small (by decide) rfl
    x_run code
    obtain ⟨d, low, high, at_⟩ := aligned (u 2)
    have back : u 2 - (u 2 + BitVec.ofNat 64 d) = 0#64 - BitVec.ofNat 64 d := by bv_omega
    have rest : (BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 d) + x).toNat = x.toNat - d := by
      bv_omega
    have forth : u 3 - (0#64 - BitVec.ofNat 64 d) = u 3 + BitVec.ofNat 64 d := by bv_omega
    simp only [at_, back, forth, mask, rest]
    obtain ⟨n, hn⟩ : ∃ n, (x.toNat - d) / 8 = n := ⟨_, rfl⟩
    have size : (BitVec.ofNat 32 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat]
      omega
    simp only [hn, size]
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · refine reload call ‹_› ?_ ?_ (done.mono fun i lt _ => ?_) next
      · x_fact
      · x_keeps
      · omega
    · x_run code 346
      simp only [mask, size, Nat.mul_div_cancel_left n (show 0 < 8 by decide)]
      refine middle (d := d) (n := n) call (by omega) next (S := fun i =>
        (False ∨ 0 ≤ i ∧ i < 0 + 8) ∨ x.toNat - 8 ≤ i ∧ i < x.toNat - 8 + 8)
        (fun i lt => by omega) n 0 _ _ _ rfl (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_
        (done.mono fun i lt t => ?_)
      · x_fact
      · x_keeps
      · exact put_hit _ _ _
      · x_fact
      · x_fact
      · x_fact
      · rcases t with old | none
        · exact old
        · omega
  · have less : x < 8#32 := BitVec.lt_def.mpr (Nat.lt_of_not_le h)
    x_run code
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · have less' : x < 4#32 := by clear * - less h'; bv_decide
      x_run code
      refine leads_branch (fun h => absurd some (by rw [h]; decide)) fun h => ?_
      have head := call.from 0 1 (BitVec.add_zero _).symm (by omega)
      have head' := call.into 0 1 (BitVec.add_zero _).symm (by omega)
      have done := start.step (w := 1) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
        (by omega) small (by decide) rfl
      x_run code 363 256
      refine leads_branch (fun h'' => ?_) fun h'' => ?_
      · have one : x = 1#32 := by clear * - less' h h''; bv_decide
        refine reload call ‹_› ?_ ?_ (done.mono fun i lt _ => .inr ?_) next
        · x_fact
        · x_keeps
        · rw [one] at lt
          exact ⟨Nat.zero_le i, lt⟩
      · have two : 2#32 ≤ x := by clear * - less' h''; bv_decide
        have two : 2 ≤ x.toNat := two
        have three : x.toNat < 4 := less'
        have tail := call.from _ 2 (behind (u 3) two) (by omega)
        have tail' := call.into _ 2 (behind (u 2) two) (by omega)
        x_run code 363 256
        refine next _ _ _ ‹_› ?_ ?_ (put_hit _ _ _) ((done.step (w := 2) (behind (u 2) two)
          (behind (u 3) two) (by omega) small (by decide) rfl).mono fun i lt _ => ?_)
        · x_keeps
        · x_fact
        · omega
    · have four : 4#32 ≤ x := by clear * - less h'; bv_decide
      have four : 4 ≤ x.toNat := four
      have head := call.from 0 4 (BitVec.add_zero _).symm (by omega)
      have head' := call.into 0 4 (BitVec.add_zero _).symm (by omega)
      have tail := call.from _ 4 (behind (u 3) four) (by omega)
      have tail' := call.into _ 4 (behind (u 2) four) (by omega)
      have done := start.step (w := 4) (j := 0) (BitVec.add_zero _).symm (BitVec.add_zero _).symm
        (by omega) small (by decide) rfl
      x_run code 256
      refine next _ _ _ ‹_› ?_ ?_ (put_hit _ _ _) ((done.step (w := 4) (behind (u 2) four)
        (behind (u 3) four) (by omega) small (by decide) rfl).mono fun i lt _ => ?_)
      · x_keeps
      · x_fact
      · omega

end BtcLean.Impl.ISA.X86.CoreSha256
