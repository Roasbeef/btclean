import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.BytesAt
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# The comparison of the bytes of two scripts

`DisconnectBlock` compares the script of the popped coin with that of the output, byte by
byte.

Checked claims:

* `leads_bytes`: equal scripts pass the comparison.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spells)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a b : Word}
  {r : Nat → Word} {bytes : List UInt8} {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The loop from the byte `k` on. -/
private theorem leads_byte_loop (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (mine : Shown (reads p) 1 (a, bytes.length)) (other : Shown (reads p) 1 (b, bytes.length))
    (first : Spells a bytes m) (second : Spells b bytes m) (small : bytes.length < 2 ^ 31)
    (k left : Nat) {u : Nat → Word} {f : Flags} (count : k + left = bytes.length)
    (more : k < bytes.length)
    (u0 : u 0 = a + BitVec.ofNat 64 k) (u3 : u 3 = b + BitVec.ofNat 64 k)
    (u2 : u 2 = b + BitVec.ofNat 64 bytes.length)
    (u6 : u 6 = readLE m (r 4 - 400#64) 8) (u5 : u 5 = r 4 - 8#64) (df : Forward u)
    (next : ∀ v g mid, Keeps [1, 4, 5, 12, 13, 14, 15] v u → Forward v →
      Changes [(r 4 - 400#64, 8)] m mid →
      readLE mid (r 4 - 400#64) 8 = readLE m (r 4 - 400#64) 8 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1803#64, v, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 849#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  unfold disconnectStack at stack
  have equal : BitVec.setWidth 8 (readLE m (b + BitVec.ofNat 64 k) 1) =
      BitVec.setWidth 8 (readLE m (a + BitVec.ofNat 64 k) 1) := by
    have one : m (a + BitVec.ofNat 64 k) = bytes[k].toBitVec := first k more
    have two : m (b + BitVec.ofNat 64 k) = bytes[k].toBitVec := second k more
    rw [readByte, readByte, one, two]
  x_run code'
  rw [ite_eq_left equal]
  x_run code'
  have nextByte : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.ofNat_add]
  have ends : (b + BitVec.ofNat 64 bytes.length = b + (BitVec.ofNat 64 k + 1#64)) ↔
      bytes.length = k + 1 := by
    rw [nextByte, BitVec.add_right_inj]
    constructor
    · intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · exact fun eq => congrArg _ eq
  refine leads_branch (fun done => ?_) fun go => ?_
  · have code' := code .disconnectBlock
    x_run code' 1803
    refine next _ _ _ ?_ ?_ (by region) (by x_fact)
    · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
    · x_fact
  · have short : k + 1 < bytes.length := by
      have ne : bytes.length ≠ k + 1 := fun eq => go (ends.mpr eq)
      omega
    cases left with
    | zero => omega
    | succ left =>
      refine leads_byte_loop code (by exact stack) mine other first second small (k + 1) left
        (by omega) short ?_ ?_ ?_ ?_ ?_ ?_ fun v g mid kept df changes back =>
          next v g mid (fun j mem => (kept j mem).trans ?_) df changes back
      case refine_7 =>
        revert j
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
      all_goals (x_fact; try exact congrArg _ nextByte)

set_option maxRecDepth 65536 in
/-- The two scripts are equal, so the code goes on to the checks of the height and of the
coinbase flag. -/
theorem leads_bytes (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (mine : Shown (reads p) 1 (a, bytes.length)) (other : Shown (reads p) 1 (b, bytes.length))
    (first : Spells a bytes m) (second : Spells b bytes m) (small : bytes.length < 2 ^ 31)
    {u : Nat → Word} {f : Flags} (u0 : u 0 = a) (u3 : u 3 = b)
    (u2 : u 2 = b + BitVec.ofNat 64 bytes.length) (u5 : u 5 = r 4 - 8#64) (df : Forward u)
    (next : ∀ v g mid, Keeps [1, 4, 5, 12, 13, 14, 15] v u → Forward v →
      Changes [(r 4 - 400#64, 8)] m mid →
      readLE mid (r 4 - 400#64) 8 = readLE m (r 4 - 400#64) 8 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1803#64, v, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 809#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  have disconnect := stack
  unfold disconnectStack at stack
  have ends : (b + BitVec.ofNat 64 bytes.length = b) ↔ bytes.length = 0 := by
    constructor
    · intro eq
      have := congrArg BitVec.toNat (BitVec.add_right_eq_self.mp eq)
      rw [BitVec.toNat_ofNat] at this
      simp at this
      omega
    · intro eq
      rw [eq]
      exact BitVec.add_zero b
  x_run code'
  refine leads_branch (fun done => ?_) fun go => ?_
  · have same : Changes [(r 4 - 400#64, 8)] m m := Changes.refl
    exact next _ _ _ (fun _ _ => rfl) df same rfl
  · have more : 0 < bytes.length := by
      have ne : bytes.length ≠ 0 := fun eq => go (ends.mpr eq)
      omega
    have code' := code .disconnectBlock
    x_run code' 849
    refine leads_byte_loop code disconnect mine other first second small 0 bytes.length
      (Nat.zero_add _) more ?_ ?_ ?_ ?_ ?_ ?_ fun v g mid kept df changes back =>
        next v g mid (fun j mem => (kept j mem).trans ?_) df changes back
    case refine_7 =>
      revert j
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
    all_goals (x_fact; try exact (BitVec.add_zero _).symm)

end BtcLean.Impl.ISA.X86.Chain
