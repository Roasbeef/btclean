import BtcLean.Impl.ISA.X86.ExecuteOverCount
import BtcLean.Impl.ISA.X86.ExecuteNops

/-!
  # The last x86-64 OP_NOP before failure

  The engine already holds one item when Next consumes opcode 202.
  The opcode method rechecks the live OP_NOP record and increments
  the operation count before constructing the error.

  Checked claims:
  * The 202nd OP_NOP reaches convT without calling its handler.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- The final counted OP_NOP enters executeOpcode with a nil payload
and prepares its own error copy before reaching any handler. -/
theorem OpcodeCall.over
    (call : OpcodeCall heap (child old) fs vm (r 14) 97 t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m) (free : StackClear live old)
    (clear : Clear old vm 440) (keep : Preserved live old 296 m heap)
    (tap : readLE heap (vm + 424) 8 = 0) (count : readLE heap (vm + 376) 8 = word 201) :
    CheckedArrives p t (OverRequest (nopInspect heap (child old)) (child old) fs vm (r 14)) := by
  obtain ⟨initial, ⟨pc, a, fl, out, tls⟩, run, load, stack, frame, g, segment, l, u,
    receiver, value, payload, length, cap', saved, inspect⟩ :=
    call.inspectNop env ctx code free keep
  dsimp only at load stack frame g segment l u receiver value payload length cap' saved inspect
  subst pc out tls
  have image := code.execute.after inspect
  have write : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  have recordByte : readLE (nopInspect heap (child old))
      (record btcdAMD64OpcodesBase 97) 1 = 97 := by
    rw [readByte, ((ctx.afterTables inspect).2 97).1]
    rfl
  have same (off : Word) (n : Nat) (fit : off.toNat + n ≤ 440) :
      readLE (nopInspect heap (child old)) (vm + off) n = readLE heap (vm + off) n := by
    have gap := (separate clear).field off.toNat n fit
    simp only [BitVec.ofNat_toNat] at gap
    exact nopInspect_framed _ _ _ _ fun i hi => le_trans (by decide) (gap i hi)
  obtain ⟨_, v, path, error⟩ :=
    requestCountError (r := a) (f := fl) (fs := fs) image.1 image.2.1
      (by rw [value]; exact recordAccess code.table 97) (by rw [value]; exact recordByte)
      engine.1.2.1 engine.2.1 (engine.apart image.2.2.1)
      ((same _ _ (by decide)).trans count) ((same _ _ (by decide)).trans tap)
      receiver stack write l u (separate (free _ _ image.2.2.1 image.2.2.2))
  rw [g] at error
  exact ⟨initial, v, run.trans path, error⟩

/-- Next has consumed OP_NOP number 202. The Step call reaches
the count-error request and retains the saved engine receiver. -/
theorem NopTokenFor.over {buf len capacity : Word}
    (req : NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk 201 t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    CheckedArrives p t (OverRequest (nopInspect t.mem (child old)) (child old) fs vm (r 14)) := by
  obtain ⟨⟨heap, token⟩, data, idx, context⟩ := req
  have engine := (returnedFrame h).engine
  have keep := data.2.2.2.2
  have method := images.method.after keep
  have read := region ctx.access.layout.read env.read
  obtain ⟨initial, v, call, op⟩ :=
    token.call data.1.2.2.2.2.2.2.2 method.1 method.2.1 read
      (region ctx.access.layout.write env.write) engine.1.2.1
  obtain ⟨_, w, path, request⟩ :=
    op.over engine env ctx code free clear keep data.2.1.2.2.2.2 context.1
  exact ⟨initial, w, call.trans path, request⟩

end BtcLean.Impl.ISA.X86.Execute
