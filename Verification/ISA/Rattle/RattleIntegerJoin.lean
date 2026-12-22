import RattleIntegerFrame

/-!
  # Complete strict encoding decisions before policy and error handling

  The header, two lengths and minimal integer checks execute on one
  loaded receiver word and one byte array. The final RIP distinguishes
  the disabled flag path from strict acceptance and all format errors.

  Checked claims:
  * Each checked path executes a common finite sequence of Rattle cycles.
  * The policy gate is selected exactly when all encoding checks pass.
  * The nil-error epilogue is selected directly exactly when the checks
    are disabled.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The complete byte condition observed before the separate policy gate. -/
def EncodingPass (n : Nat) (r : Nat → Word) (m : Memory) : Prop :=
  let a := firstLength m r
  let b := secondLength a m r
  HeaderPass n r m ∧ InnerPass n r m ∧
    MinimalInteger a (m (r 3 + 4)).toNat (m (r 3 + 5)).toNat ∧
    (m (r 3 + word (a + 4))).toNat = 2 ∧
    MinimalInteger b (m (r 3 + word (a + 6))).toNat (m (r 3 + word (a + 7))).toNat

/-- Every completed encoding path preserves the loaded verification
flags and caller frame and reaches the selected machine branch. -/
def EncodingDecision (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (t : State) : Prop :=
  EncodingFrame (withFlags m r) m fs t ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 452 ↔ EncodingPass n r m) ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ↔ ¬checksHeader (withFlags m r 2)) ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 452 ∨
      t.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨ encodingErrorPC t.pc)

private theorem and_then {s : State} {post result : Nat → State → Prop} (first : Segment p s post)
    (next : ∀ k t, post k t → t.pc.toNat < 2 ^ 47 → Segment p t (fun j u => result (k + j) u)) :
    Segment p s result := by
  obtain ⟨pc, k, t, path, run, out⟩ := first
  have user : t.pc.toNat < 2 ^ 47 := by
    cases path with
    | refl => exact pc
    | tail _ step =>
      obtain ⟨_, _, _, _, _, _, _, target⟩ := step
      exact target
  obtain ⟨_, j, u, trace, last, done⟩ := next k t out user
  exact ⟨pc, k + j, u, path.trans trace, run.append last, done⟩

/-- The pinned verification-flag and strict DER checks reach the policy
gate if and only if all header and integer conditions pass. When all
verification bits are clear they reach the nil-error epilogue instead. -/
theorem signature_decision {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (access : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) n) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, f, m, fs⟩
      (fun _ t => EncodingDecision n r m fs t) := by
  apply and_then (signature_layout mapped ex receiver aligned size small access)
  intro _ u layout user
  have frame := layout.frame
  by_cases first : u.pc = btcdAMD64CheckSignatureEncodingBase + 179
  case neg =>
    refine Segment.stop user ⟨frame, ?_, layout.targets.2, .inr (layout.sites first)⟩
    refine ⟨fun atGate => (layout.targets.1 atGate).elim, fun pass => ?_⟩
    exact (first (layout.continue_iff.1.mpr ⟨pass.1, pass.2.1⟩)).elim
  obtain ⟨header, inner⟩ := layout.continue_iff.1.mp first
  have gate := header.1
  have lo := header.2.1
  have hi := header.2.2.1
  obtain ⟨count, lenA, lenB⟩ := layout.lengths first
  have ptr : u.regs 3 = r 3 := frame.ptr
  have span := access gate lo hi
  have read4 : UserSpan p.readable (u.regs 3 + 4) 1 := by
    rw [ptr]
    exact span.field 4 1 (by omega)
  have read5 : UserSpan p.readable (u.regs 3 + 5) 1 := by
    rw [ptr]
    exact span.field 5 1 (by omega)
  have left := signature_left (f := u.flags) (fs := fs) mapped ex lenA (firstLength_lt m r) read4 read5
  have atLeft : (⟨btcdAMD64CheckSignatureEncodingBase + 179, u.regs, u.flags, m, fs⟩ : State) = u := by
    rw [← first, ← frame.1, ← frame.2.1]
  rw [atLeft] at left
  apply and_then left
  intro _ v leftDone still
  obtain ⟨kept, nEq, aEq, bEq, noPolicy, noNil, test⟩ := leftDone.observed
  rw [ptr] at test
  have middle := frame.trans kept
  by_cases second : v.pc = btcdAMD64CheckSignatureEncodingBase + 293
  case neg =>
    refine Segment.stop still ⟨middle, ?_, ?_, .inr (.inr (leftDone.sites second))⟩
    · exact ⟨fun pc => (noPolicy pc).elim, fun pass => (second (test.mpr pass.2.2.1)).elim⟩
    exact ⟨fun pc => (noNil pc).elim, fun off => (off gate).elim⟩
  have ptr' : v.regs 3 = r 3 := middle.ptr
  have body : UserSpan p.readable (v.regs 3) n := by rw [ptr']; exact span
  have right := signature_right (f := v.flags) (fs := fs) mapped ex
    (nEq.trans (count.trans size)) small inner.2.1 (aEq.trans lenA) (bEq.trans lenB)
    (secondLength_lt _ _ _) body
  have atRight : (⟨btcdAMD64CheckSignatureEncodingBase + 293, v.regs, v.flags, m, fs⟩ : State) = v := by
    rw [← second, ← middle.1, ← middle.2.1]
  rw [atRight] at right
  apply right.mono
  intro _ t rightDone
  obtain ⟨same, notNil, rightTest⟩ := rightDone.observed
  rw [ptr'] at rightTest
  refine ⟨middle.trans same, ?_, ?_, rightDone.sites.imp_right Or.inr⟩
  · exact ⟨fun pc => ⟨header, inner, test.mp second, rightTest.mp pc⟩,
      fun pass => rightTest.mpr pass.2.2.2⟩
  exact ⟨fun pc => (notNil pc).elim, fun off => (off gate).elim⟩

#assert_axioms signature_decision

end BtcLean.Impl.ISA.X86.Rattle
