import BtcLean.Impl.ISA.X86.EngineWitnessSigOrigin

/-!
  # The x86-64 CHECKSIG stack result

  Checked claims:
  * The actual zero result and flags bypass the null-fail path.
  * Room in the existing main stack and the disabled write barrier
    let the handler publish the selected slice in the original array.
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


variable {f last : State}


/-- The handler published the chosen slice and is about to restore its frame. -/
def SigPlacedAt (e t : State) (addr width : Word) : Prop :=
  CheckedTrace permissions e t ∧ t.pc = btcdAMD64OpcodeCheckSigBase + 2705 ∧
  t.regs 4 = resultSP ∧ t.regs 14 = 0x6000 ∧ t.fsBase = e.fsBase ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.mem = StackPush.write e.mem (window 0) (window 2) 0 addr width width

/-- The original nil-slice publication is the empty case. -/
def SigPlaced (e t : State) : Prop := SigPlacedAt e t 0 0

/-- The room test and barrier check permit writing the selected
slice into slot zero of the original stack, without growing it. -/
theorem SigOrigin.placeWith {bits : Word} (orig : SigOrigin s e bits) {addr width : Word}
    (code : CheckSigCode s.mem) (env : Setup permissions live old s.mem)
    (selected : CheckedArrives permissions e (fun a =>
      a.pc = btcdAMD64OpcodeCheckSigBase + 2512 ∧ a.regs 4 = resultSP ∧
      a.regs 14 = 0x6000 ∧ a.fsBase = e.fsBase ∧ a.regs 46 = e.regs 46 ∧
      a.regs 47 = e.regs 47 ∧ a.regs 9 = window 0 ∧ a.regs 0 = width ∧
      a.regs 1 = addr ∧ a.mem = e.mem)) :
    ∃ t, SigPlacedAt e t addr width := by
  have hot := code.handler.after orig.higher.kept
  have setup := env.after orig.higher.kept
  obtain ⟨_, a, start, here, frame, thread, fs, l0, h0, engine, size, data, same⟩ := selected
  have room := sigRoom (m := a.mem) (r := a.regs) (f := a.flags) (fs := a.fsBase)
    (d := 0) (slots := 1003) (main := window 2)
    (by rw [same]; exact hot.1) hot.2.1 (readable (by decide)) engine
    (by rw [same]; exact orig.header) (by decide) (by decide)
  rw [← here] at room
  obtain ⟨_, u, path, pc, top, _, th, tls, l, h, vm, main, depth, len, ptr, mem⟩ := room
  have recv : Allocated permissions live old (window 0) 440 :=
    allocate initial (by decide) (by decide)
  have array : Allocated permissions live old (window 2) 24 :=
    allocate (fun _ h => h.1.trans_le (by decide)) (by decide) (by decide)
  have write : UserSpan permissions.writable (StackPush.slot (window 2) 0) 24 := array.2.1
  have store := storeSig (m := u.mem) (r := u.regs) (f := u.flags) (fs := u.fsBase) (d := 0)
    (by rw [mem, same]; exact hot.1) hot.2.1 (missesText recv.2.1 hot.2.1)
    (missesText write hot.2.1) recv.2.1 write
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
    setup.flag (by rw [mem, same]; exact setup.disabled) vm main depth (ptr.trans data)
  rw [← pc] at store
  obtain ⟨_, t, fill, dest, rsp, _, g, seg, lo, hi, done⟩ := store
  refine ⟨t, (start.trans path).trans fill, dest, rsp.trans (top.trans frame),
    g.trans (th.trans thread), seg.trans (tls.trans fs),
    lo.trans (l.trans (l0.trans orig.abi.2.1)), hi.trans (h.trans (h0.trans orig.abi.2.2)), ?_⟩
  rw [done, mem, same, len, size]

/-- The clear-flag caller writes the selected slice. -/
theorem SigOrigin.place (orig : SigOrigin s e) {addr width : Word}
    (code : CheckSigCode s.mem) (env : Setup permissions live old s.mem)
    (selected : CheckedArrives permissions e (fun a =>
      a.pc = btcdAMD64OpcodeCheckSigBase + 2512 ∧ a.regs 4 = resultSP ∧
      a.regs 14 = 0x6000 ∧ a.fsBase = e.fsBase ∧ a.regs 46 = e.regs 46 ∧
      a.regs 47 = e.regs 47 ∧ a.regs 9 = window 0 ∧ a.regs 0 = width ∧
      a.regs 1 = addr ∧ a.mem = e.mem)) :
    ∃ t, SigPlacedAt e t addr width :=
  orig.placeWith code env selected

/-- The skipped verifier pushes the empty slice in slot zero
of the original array. Its only other write is the active depth. -/
theorem Skipped.storeWith {bits : Word} (skip : Skipped signature p e)
    (orig : SigOrigin s e bits)
    (mask : ((bits.truncate 32).zeroExtend 64).getLsbD 9 = false)
    (code : CheckSigCode s.mem)
    (env : Setup permissions live old s.mem) : ∃ t, SigPlaced e t := by
  have hot := code.handler.after orig.higher.kept
  have enter := sigFalseWith (r := e.regs) (f := e.flags) (fs := e.fsBase)
    hot.1 hot.2.1 (readable (by decide)) skip.args.1
    (by rw [skip.result.1]; decide) orig.policy.1 orig.policy.2 mask
  rw [← skip.pc] at enter
  obtain ⟨valid, a, start, here, frame, _, thread, fs, l0, h0, engine, zero, nil, same⟩ := enter
  exact orig.placeWith (addr := 0) (width := 0) code env
    ⟨valid, a, start, here, frame.trans skip.top.1, thread.trans skip.top.2,
      fs, l0, h0, engine, zero, nil, same⟩

/-- A failed parse writes the nil slice with the clear-flag engine. -/
theorem Skipped.store (skip : Skipped signature p e)
    (orig : SigOrigin s e) (code : CheckSigCode s.mem)
    (env : Setup permissions live old s.mem) : ∃ t, SigPlaced e t :=
  skip.storeWith orig (by decide) code env

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
