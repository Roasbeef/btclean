import BtcLean.Impl.ISA.RV64.EngineWitnessFindPrepare

/-!
  # Appending a retained interval in the RV64 deletion loop

  Checked claims:
  * The cursor checks and bounded runtime copy reach the next comparison.
  * The header and retained bytes now describe exactly the old output
    followed by the unremoved script interval.
  * One loop step includes the checked prefix tests and opcode read.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- Starting at the cursor checks, the scan copies exactly the retained
interval and reaches the comparison with all previous output intact. -/
theorem FindAt.emit (state : FindAt h bytes idx cut output changed s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindTesting h bytes idx (output ++ findChunk h cut idx) changed t := by
  have bound : idx ≤ 25 := by have := state.cursor; simp at this; omega
  obtain ⟨u, path, pc, link, sp, g, dst, src, n, saved⟩ := state.prepare
  have locals : Framed s.mem u.mem (findSP + 8) 112 := by rw [saved]; exact findSpills_frame
  have first := FindFrame.locals locals
  have view := state.view.after first
  have stored : ∀ i (hi : i < output.length),
      u.mem (deletionPtr + word i) = output[i].toBitVec := by
    intro i hi
    have small := hi.trans_le (state.room.1.trans (state.room.2.trans bound))
    exact (locals.byte (separate (by decide) (by decide) (by decide)) small).trans
      (state.stored i hi)
  obtain ⟨w, move, site, top, thread, frame, result⟩ :=
    view.append pc link (.inl rfl) ⟨sp, g⟩ dst src n bound state.room.1 state.room.2 stored
  have next := view.after (.output frame)
  have code := next.code 4 rfl
  have kept := first.trans (.output frame)
  rw [saved] at frame
  obtain ⟨cursor, flag, header⟩ := findSpills_read frame
  obtain ⟨t, steps, test, stack, go, width, len, pos, bit, same⟩ :=
    findEmitted code.1 code.2.1 (readable (by decide)) (by decide) top
      next.slots.2.2.2.2.2.2 next.slots.2.2.2.1 cursor flag
  rw [← site] at steps
  refine ⟨t, ((FindTrace.checked path).trans move).trans (FindTrace.checked steps),
    same.symm ▸ kept, same.symm ▸ next, test, ⟨stack, go.trans thread⟩, ⟨width, len, pos, bit⟩,
    same.symm ▸ header, state.cursor, findChunk_room view.size bound state.room.1 state.room.2, ?_⟩
  rw [same]
  exact result

/-- A complete iteration appends the retained interval, skips a matching
signature push, and advances to the next instruction or the final test. -/
theorem FindAt.step (state : FindAt h bytes idx cut output changed s) :
    let next := if idx = 2 ∧ bytes = h then 23 else idx
    let bit := if idx = 2 ∧ bytes = h then true else changed
    let data := output ++ findChunk h cut idx
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      (if next = 25 then FindLast h bytes data bit t
       else FindAt h bytes (if next = 2 then 23 else next + 1) next data bit t) := by
  obtain ⟨u, first, frame, test⟩ := state.emit
  obtain ⟨t, last, kept, result⟩ := test.advance
  exact ⟨t, first.trans (FindTrace.checked last), frame.trans kept, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
