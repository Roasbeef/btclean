import BtcLean.Impl.ISA.RV64.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.RV64.Chain.BtcdHashToBig
import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.RV64.Chain.Model.Library

/-!
  # The assumptions about btcd can hold together

  The theorems of this directory assume contracts for the library, loaded
  code and a caller that has prepared a call. This module gives one program and
  one memory with all of this, for all arguments and all inputs. So the
  assumptions do not contradict each other.

  Checked claims:
  * `exists_start`: there are a program and a memory that meet all assumptions
    at once. The arguments in the registers and the bytes of the input are
    free.
  * `runs_hashToBig` and `runs_compactToBig`: these functions return in this
    program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory Text.Mapped)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- One program and one memory meet the assumptions about the library, the
code, the constants and the caller. The function may have `spill` bytes for
its arguments, `depth` bytes of stack besides that of the library, and the
cost of `calls` library calls. The input is at the address `input`. -/
theorem exists_start (bytes : Array (BitVec 8)) (small : bytes.size ≤ 0x100000) (r : Nat → Word)
    {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ (G : Program) (S : Given) (q : Nat → Word) (m : Memory),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → q k = r k) ∧ Runtime G ∧ BigLibrary G ∧
      Linked G.p BtcdJumpsRV64.image m ∧ Linked G.p BtcdWorkRV64.image m ∧
      Linked G.p BtcdHeaderRV64.image m ∧
      Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType ∧
      Constant S btcdRV64WordTypeBase btcdRV64WordType ∧
      Ready G S q m [(q 2 + 8#64, spill)] [(input, bytes.size)] (G.deep + depth)
        (calls * G.fee) ∧
      Owned G.p.readable G.p.writable 8 (q 2 + 8#64, spill) ∧
      Shown G.p.readable 8 (input, bytes.size) ∧ Text.Mapped input bytes m := by
  refine ⟨simple, given (parts bytes),
    fun k => if k = 1 then 0#64 else if k = 2 then 0x28000000#64 else if k = 27 then
      0x0f000000#64 else r k, first (parts bytes), fun k one two thread => ?_, simple_runtime,
    simple_bigLibrary, jumps_linked small, work_linked small, header_linked small,
    bigIntType_constant small, wordType_constant small, start_ready (images_fit small) guard_mem
      (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨?_, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩ ?_ ?_
      (List.pairwise_singleton _ _) ?_,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_, fun i lt => ?_⟩,
    ⟨show 0x0f001000 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩,
    (input_constant small).mapped⟩
  · dsimp only
    rw [ite_eq_right one, ite_eq_right two, ite_eq_right thread]
  · change 0x20000000 + (0x1000 + depth) ≤ 0x28000000
    omega
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    change 0x28000000 ≤ 0x28000008 ∧ 0x28000008 + spill ≤ 0x30000000
    omega
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    change 0x0f001000 + bytes.size ≤ _
    omega
  · change calls * 0x10000 ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x10000000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · change 0x0f001000 + bytes.size ≤ _
    omega

/-- HashToBig returns in this program, for each hash. So its theorem says
something. -/
theorem runs_hashToBig (hash : Array (BitVec 8)) (size : hash.size = 32) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory), r 10 = input ∧ Text.Mapped (r 10) hash m ∧
      Leads G.p G.lib ⟨btcdRV64HashToBigBase, r, m⟩
        (Returned G ⟨btcdRV64HashToBigBase, r, m⟩ [(r 2 + 8#64, 8)] (2 * G.fee) fun q heap =>
          NewBig G m heap (q 10) (number m (r 10) 32)) := by
  obtain ⟨G, S, r, m, args, rt, big, jumps, work, _, type, _, ready, _, shown, mapped⟩ :=
    exists_start hash (by omega) (fun _ => input) (spill := 8) (depth := 96) (calls := 2)
      (by decide) (by decide) (by decide)
  have at_ := args 10 (by decide) (by decide) (by decide)
  rw [size, ← at_] at ready shown
  rw [← at_] at mapped
  exact ⟨G, r, m, at_, mapped, leads_hashToBig rt big jumps work type ready
    ⟨Nat.mod_one _, shown.read⟩⟩

/-- CompactToBig returns in this program, for each argument. -/
theorem runs_compactToBig (x : Word) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory), r 10 = x ∧
      Leads G.p G.lib ⟨btcdRV64CompactToBigBase, r, m⟩
        (Returned G ⟨btcdRV64CompactToBigBase, r, m⟩ [(r 2 + 8#64, 8)] (3 * G.fee) fun q heap =>
          NewBig G m heap (q 10) (compactBig (bitsOf (r 10)))) := by
  obtain ⟨G, S, r, m, args, rt, big, jumps, work, _, type, word, ready, spill, _⟩ :=
    exists_start #[] (by decide) (fun _ => x) (spill := 8) (depth := 128) (calls := 3)
      (by decide) (by decide) (by decide)
  exact ⟨G, r, m, args 10 (by decide) (by decide) (by decide),
    leads_compactToBig rt big jumps work type word { ready with
      shown := fun _ mem => by cases mem
      separate := ⟨away_nil, trivial⟩ } spill⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
