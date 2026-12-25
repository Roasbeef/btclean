import BtcLean.Impl.ISA.RV64.ExecuteSwitchState

/-!
  # Entering the locking Step on the original stack

  Checked claims:
  * The first drop preserves both headers and the saved tokenizer pointer.
  * The loop tests the actual false and nil return and calls Step.
  * Every prior stack slot and the original engine controls survive.
  * The new script starts at byte zero, opcode zero and charge zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- Updating the ordinal and calling DropN preserve the locking
header, tokenizer spill and remaining push conditions. -/
theorem SwitchInputs.dropped {next : Word}
    (inputs : SwitchInputs (base old) vm pair data len cap heap)
    (fields : PushFields heap vm 0) (control : PushControl vm out heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (apart : DisjointRead vm 440 pair 48) :
    SwitchInputs (base old) vm pair data len cap t.mem ∧
      PushFields t.mem vm 0 ∧ PushControl vm out t.mem := by
  have stack : readLE t.mem (base old + 248) 8 = vm + 176 := by
    rw [req.stack regions (by decide)]
    have sep := ((separate clear).1.flip.storeField 160 8 (by decide)).field 248 8 (by decide)
    exact (sep.read_store _ _).trans inputs.saved
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE t.mem (pair + off) 8 = readLE heap (pair + off) 8 := by
    have gap := (apart.storeField 160 8 (by decide)).field off.toNat 8 fits
    refine (req.2.2.2.2.2.2.2 _ _ ?_ ?_).trans ?_
    · simpa using headers.field off.toNat 8 fits
    · exact (clearPair.field fits).2.1.storeField 72 56 (by decide)
    apply DisjointRead.read_store
    simpa using gap
  refine ⟨⟨stack, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp (disch := decide) only [req.engine regions clear, DisjointRead.read_field]
    exact inputs.zero
  · simp (disch := decide) only [req.engine regions clear, DisjointRead.read_field]
    exact inputs.ptr
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using inputs.locking
  · simp (disch := decide) only [PushFields, req.engine regions clear, DisjointRead.read_field]
    exact fields
  simp (disch := decide) only [PushControl, req.engine regions clear, DisjointRead.read_field]
  exact control

/-- The call to Step occurs on exactly the memory written by the switch. -/
theorem SwitchInputs.resumeEffect
    (inputs : SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (state : PushData p live m old vm main ra data 0 n tokens t.mem)
    (fields : PushFields t.mem vm 0) (control : PushControl vm out t.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (engine : Allocated p live old vm 440)
    (headers : Allocated p (withObject live vm 440) old pair 48)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : tokens.length ≤ 1000) (size : r 11 = word pk.length) (nonzero : r 11 ≠ 0) :
    CheckedArrives p t (fun u =>
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat tokens.length 0 0 u ∧
      PushItems p live m old main data n tokens u.mem ∧
      PushControl vm out u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧
      u.mem = switched t.mem (base old) vm (r 10) (r 11) (r 12)) := by
  have layout := ReadLayout.ofParser env images image ctx engine clear free
  obtain ⟨before, ⟨loc, rs, heap⟩, run, _, last, ret, rsp, tg, more, nil, _, mem⟩ :=
    inputs.run pc top thread env images layout state.kept engine headers state.calls
      state.plain nonzero
  dsimp only at ret rsp tg more nil mem
  subst loc heap
  obtain ⟨kept, post, calls, header, unchanged, ordinal, charged, code, prior⟩ :=
    switched_state state.kept fields state.calls state.header control clear free engine apart
      array (by omega) (r 10) (r 11) (r 12)
  have fresh : Scan.Fresh (switched t.mem (base old) vm (r 10) (r 11) (r 12)) (vm + 176)
      (r 10) (word pk.length) (word (r 12).toNat) := by
    rw [← size, show word (r 12).toNat = r 12 by simp [word]]
    exact installed_fresh _ _ _ _ _ _ layout.apart.flip
  have input := fresh.input (sp := base old) (size := 296) (fun _ _ _ => rfl)
    layout.tables layout.flag (env.after kept).disabled
    (fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (image.afterTables ctx.outside kept)
  obtain ⟨_, _, _, _, previous, _, err⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at previous err
  have loop := images.loop.after kept
  obtain ⟨u, check, start, call, stack, ptr, thread, eq⟩ :=
    again loop.1 loop.2.1 layout.read layout.aligned rsp more nil calls.2.2.2.2
  refine ⟨u, (run.tail last).trans check, ?_, ?_⟩
  · refine ⟨start, call, stack, ptr, thread.trans tg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [eq]
    · exact post
    · exact ⟨calls.2.1, calls.2.2.2.1, calls.2.2.2.2⟩
    · exact header
    · exact input
    · exact previous
    · exact ordinal
    · exact charged
    · exact kept
  rw [eq]
  exact ⟨state.items.keep prior kept, unchanged, code, err, rfl⟩

/-- The loop calls Step on the original locking slice at index one
with the stack prefix, saved links, script bytes and tables intact. -/
theorem SwitchInputs.resume
    (inputs : SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (state : PushData p live m old vm main ra data 0 n tokens t.mem)
    (fields : PushFields t.mem vm 0) (control : PushControl vm out t.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (engine : Allocated p live old vm 440)
    (headers : Allocated p (withObject live vm 440) old pair 48)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : tokens.length ≤ 1000) (size : r 11 = word pk.length) (nonzero : r 11 ≠ 0) :
    CheckedArrives p t (fun u =>
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat tokens.length 0 0 u ∧
      PushItems p live m old main data n tokens u.mem ∧
      PushControl vm out u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0) := by
  obtain ⟨u, run, ready, items, ctrl, code, err, _⟩ :=
    inputs.resumeEffect pc top thread state fields control env images image ctx
      clear free engine headers apart array bound size nonzero
  exact ⟨u, run, ready, items, ctrl, code, err⟩

end BtcLean.Impl.ISA.RV64.Execute
