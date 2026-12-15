import BtcLean.Impl.ISA.X86.EngineWitnessStripLoop

/-!
  # Reaching the first checked Next call of the separator filter

  Checked claims:
  * The linked call follows the reached initialization and saves
    its own loop state and continuation in the same frame.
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

/-- At the Next entry the actual caller, receiver and link are live. -/
structure StripNext (s t : State) : Prop where
  /-- The caller starts at the linked output stores. -/
  start : StripLoop s
  /-- The stores and the call form a checked trace. -/
  trace : CheckedTrace permissions s t
  /-- The callee is the linked ScriptTokenizer.Next. -/
  pc : t.pc = btcdAMD64NextBase
  /-- The callee receives the local object. -/
  arg : t.regs 0 = stripSP + 88
  /-- The same caller and reserved registers are available to Next. -/
  caller : t.regs 4 = stripSP ∧ t.regs 5 = stripSP + 192 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- Only the loop stores and the CALL have modified memory. -/
  mem : t.mem = stripPush s.mem stripSP (s.regs 6)

/-- Each ready loop state invokes the tokenizer with the just-saved header. -/
theorem StripLoop.invoke (ready : StripLoop s)
    (mapped : BtcLean.Impl.Btcd.RiscV.Text.Mapped
      btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw s.mem)
    (ex : UserSpan permissions.executable btcdAMD64RemoveOpcodeRawBase
      btcdAMD64RemoveOpcodeRaw.size) : ∃ t, StripNext s t := by
  obtain ⟨_, t, path, pc, mem, sp, dx, bp, g, lo, hi, fs⟩ :=
    stripNext (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex
      (writable (by decide) (by decide)) ready.ready
  rw [← ready.pc] at path
  obtain ⟨stack, thread, low, high⟩ := ready.caller
  exact ⟨t, ready, path, pc, dx, ⟨sp, bp.trans stack, g.trans thread, fs,
    lo.trans low, hi.trans high⟩, mem⟩

/-- The first checked call is reached using exactly the selected signing
branch, the complete slice and the just-initialized receiver. -/
theorem SigningCut.firstToken (cut : SigningCut u v 107)
    (entry : LegacyHashAt m body i h bytes method j t u)
    (code : SigningImages v.mem) (size : h.length = 20) :
    ∃ k s y, StripCall u v k ∧ CheckedTrace permissions k s ∧
      s.fsBase = k.fsBase ∧ s.mem = stripMemory k ∧ StripNext s y := by
  obtain ⟨k, init⟩ := cut.filter entry code size
  obtain ⟨s, path, ready, fs, mem⟩ := init.initialize
  obtain ⟨mapped, ex, _⟩ := init.images.strip
  obtain ⟨y, call⟩ := ready.invoke (Eval.preserve path mapped ex) ex
  exact ⟨k, s, y, init, path, fs, mem, call⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
