import BtcLean.Impl.ISA.X86.EngineWitnessFindPrepare

/-!
  # One iteration of the x86-64 deletion loop

  Checked claims:
  * The bounded runtime move copies the retained interval and
    resumes the caller at +315 with its saved arguments.
  * The checked comparison and opcode reader determine the next
    cursor and the deletion flag.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The caller appends the exact retained bytes and reloads the
saved cut, current flag and prior pattern for the prefix test. -/
theorem FindAt.emit (state : FindAt h bytes idx cut output changed s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindTesting h bytes idx (output ++ findChunk h cut idx) changed t := by
  have bound : idx ≤ 25 := by have := state.cursor; simp at this; omega
  obtain ⟨u, path, pc, sp, bp, thread, lo, hi, dst, src, n, saved⟩ := state.prepare
  have locals : Framed s.mem u.mem (findSP - 8) 128 := by
    rw [saved]
    exact findLocals_frame
  have link : readLE u.mem findSP 8 = btcdAMD64FindAndDeleteBase + 315 := by
    rw [saved, findLocalsSaved, findAppend, readLE_store64]
  have view := state.view.after (.locals locals)
  have stored : ∀ i (hi : i < output.length),
      u.mem (deletedPtr + word i) = output[i].toBitVec := by
    intro i hi
    exact (locals.byte (separate (by decide) (by decide) (by decide))
      (hi.trans_le (state.room.1.trans (state.room.2.trans bound)))).trans (state.stored i hi)
  obtain ⟨v, move, back, top, base, go, low, high, frame, contents⟩ :=
    view.append pc link (.inl rfl) ⟨sp, bp, thread, lo, hi⟩ dst src n bound
      state.room.1 state.room.2 stored
  have keep := (FindFrame.locals locals).trans (.output frame)
  have now := state.view.after keep
  have code := now.code.code 3 rfl
  rw [saved] at frame
  obtain ⟨idxAt, flag, header⟩ := findLocals_read frame
  obtain ⟨_, t, entry, site, mem, stack, rp, g, bot, up, _, width, size, pos, bit⟩ :=
    findEmitted (fs := v.fsBase) (f := v.flags) code.1 code.2.1
      (readable (by decide)) top now.slots.2.2.2.2.2.2.2.2 now.slots.2.2.2.2.2.1 idxAt flag
  rw [← back] at entry
  refine ⟨t, ((FindTrace.checked path).tail (.inr move)).trans (FindTrace.checked entry),
    by rw [mem]; exact keep, by rw [mem]; exact now, site,
    ⟨stack, rp.trans base, g.trans go, bot.trans low, up.trans high⟩, ⟨width, size, pos, bit⟩,
    by rw [mem]; exact header, state.cursor, ?_, by rw [mem]; exact contents⟩
  rw [List.length_append, findChunk_length state.view.size bound]
  obtain ⟨_, _⟩ := state.room
  omega

/-- The scanner retains the bytes between cuts, consumes an exact
match if present and then advances or enters the terminal branch. -/
theorem FindAt.step (state : FindAt h bytes idx cut output changed s) :
    let next := if idx = 2 ∧ bytes = h then 23 else idx
    let bit := if idx = 2 ∧ bytes = h then true else changed
    let data := output ++ findChunk h cut idx
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      (if next = 25 then FindLast h bytes data bit t
       else FindAt h bytes (if next = 2 then 23 else next + 1) next data bit t) := by
  obtain ⟨u, path, first, test⟩ := state.emit
  obtain ⟨t, step, last, result⟩ := test.advance
  exact ⟨t, path.trans (FindTrace.checked step), first.trans last, result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
