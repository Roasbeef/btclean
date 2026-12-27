import BtcLean.Impl.ISA.X86.CoreShortHash.BlockCall

/-!
  # The block functions of SHA-1 and RIPEMD-160 on x86-64

  Checked claims:

  * a block function returns to its caller with the chaining words after the
    block
  * it keeps the registers of the System V convention
  * it only changes the chaining words and its frame
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining block block_size rounds_one rounds_size)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect
open Wide (Returned Within user)

variable {h : ShortHash} {run : BlockRun h} {p : Permissions} {lib : Library} {u : State}

/-- The recorded words have the values of the new chaining words. -/
private theorem new_words (run : BlockRun h) (u : State) :
    Words run.table (entryAssignment h u)
      (h.compress (chaining u.mem (u.regs 7)) (block (h.words (slice u.mem (u.regs 6) 64)) 0))
      run.news := by
  refine compress_run run.ready ?_ ?_ run.compressed
  · refine names_words run.opens (by decide) (by decide) (by decide) (by simp [chaining])
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · refine names_words run.opens (by decide) (by decide) (by decide) (block_size _ _)
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A linked block function computes the compression function of its hash. -/
theorem block_leads (call : BlockCall run p u) :
    Wide.Leads p lib u (Returned Wide.saved u (blockWrites u) fun _ m =>
      chaining m (u.regs 7) =
        h.rounds (chaining u.mem (u.regs 7)) (slice u.mem (u.regs 6) 64)) := by
  have fits : (blockSetting run.table run.code).Fits (entryAssignment h u)
      (p.limit (Within (blockWrites u))) u.mem :=
    ⟨run.ready, call.layout, call.loaded.mapped, call.loaded.executable⟩
  refine (run.leads _ _ lib u fits call.holds).unlimited.bind fun v ⟨at_, kept⟩ => ?_
  have changes := Wide.changes_of_frozen kept
  refine Setting.returned (G := blockSetting run.table run.code) (A := entryAssignment h u)
    ⟨run.ready, call.layout.unlimited, loaded_frozen call.loaded fun x out => ?_⟩ at_ run.back
    run.top (BitVec.sub_add_cancel _ _) run.regs (fun i _ => entry_kept h u i) rfl call.forward
    call.back.1 call.back.2 changes call.clear ?_
  · exact kept x fun ⟨low, ok, _⟩ => out ⟨low, ok⟩
  · have row : ∀ j < 3, (nth Cells.unknown j
        (five (fun i => nth (.const 0) i run.news) 0)).Holds run.table (entryAssignment h u)
          (readLE ((Shape.mk 3 0 20 1 true).view (entryAssignment h u) v.mem)
            (0#64 + BitVec.ofNat 64 (8 * j)) 8) := by
      intro j lt
      rw [BitVec.zero_add]
      exact Cells.fitsRow_holds run.state j (at_.cells 2 ⟨3, 0, 20, 1, true⟩ rfl j (by simp; omega))
    have words := new_words run u
    have size := rounds_size h (state := chaining u.mem (u.regs 7)) (by simp [chaining])
      (slice u.mem (u.regs 6) 64)
    rw [rounds_one] at size ⊢
    refine Array.ext (by rw [size]; simp [chaining]) fun k lt lt' => ?_
    have small : k < 5 := by simpa [chaining] using lt
    have word := five_holds.mp row k small
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.zero_add,
      words.den k, getElem!_pos (h.compress _ _) k lt'] at word
    simp only [chaining, Array.getElem_ofFn]
    refine (congrArg UInt32.ofBitVec (Eq.trans ?_ word))
    exact congrArg (fun a => (readLE v.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _).symm

end BtcLean.Impl.ISA.X86.CoreShortHash
