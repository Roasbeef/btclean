import BtcLean.Impl.ISA.X86.EngineWitnessLegacySite

/-!
  # The measured x86-64 legacy digest request

  Checked claims:
  * The base verifier calls the installed hasher with the returned
    script slice, selected index, embedded transaction and hash type.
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

/-- The actual call, argument registers and sole memory change at
the legacy digest entry all belong to the same two states. -/
structure LegacyHashCall (i : Nat) (method : UInt8) (t u : State) : Prop where
  /-- The real instructions reach this call with checked permissions. -/
  trace : CheckedTrace permissions t u
  /-- The linked callee is next. -/
  pc : u.pc = btcdAMD64CalcSignatureHashBase
  /-- The base verifier pushed the +101 link. -/
  mem : u.mem = storeLE 8 t.mem removalSP (btcdAMD64BaseSigVerifierVerifyBase + 101)
  /-- The stack, frame pointer, goroutine and zero registers are retained. -/
  caller : u.regs 4 = removalSP ∧ u.regs 5 = removalSP + 160 ∧
    u.regs 14 = 0x6000 ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- All three script slice words are the removal result. -/
  script : u.regs 0 = t.regs 0 ∧ u.regs 3 = t.regs 3 ∧ u.regs 1 = t.regs 1
  /-- The selected method, embedded transaction and input index are loaded. -/
  args : u.regs 7 = method.toBitVec.zeroExtend 64 ∧ u.regs 6 = window 0 + 8 ∧
    u.regs 8 = word i

/-- The completed removal and the retained upper caller interval
supply the four loads and the original return slice at the actual call. -/
theorem RemovalResult.hashCall (result : RemovalResult h bytes j s t)
    (site : LegacySite m i method j) : ∃ u, LegacyHashCall i method t u := by
  have image := site.code.after result.kept
  have arg := result.receiver.trans site.pointer
  have engine : readLE t.mem (resultSP + 432) 8 = window 0 :=
    (result.upper _ _ (by decide) (by decide)).trans site.engine
  obtain ⟨_, u, path, pc, ax, bx, cx, di, si, index, sp, bp, thread, _, lo, hi, mem⟩ :=
    callLegacyDigest (fs := t.fsBase) (f := t.flags) image.1 image.2.1
      (writable (by decide) (by decide)) (readable (by decide))
      (readable (by decide)) (readable (by decide)) arg engine result.removed.caller.1
  rw [← result.removed.pc] at path
  obtain ⟨_, frame, g, low, high⟩ := result.removed.caller
  refine ⟨u, path, pc, mem, ⟨sp, bp.trans frame, thread.trans g, lo.trans low, hi.trans high⟩,
    ⟨ax, bx, cx⟩, ?_, si, ?_⟩
  · rw [di, result.upper _ _ (by decide) (by decide), site.hashType]
    simp
  exact index.trans ((result.upper _ _ (by decide) (by decide)).trans site.index)

/-- The pushed link is the only store during the call. -/
theorem LegacyHashCall.frame (call : LegacyHashCall i method t u) :
    Framed t.mem u.mem removalSP 8 := by
  intro addr n gap
  rw [call.mem, gap.read_store]

/-- Every upper caller read after the argument area survives the link. -/
theorem LegacyHashCall.upper (call : LegacyHashCall i method t u) :
    RemovalUpper t.mem u.mem := by
  intro addr n lo hi
  exact call.frame _ _
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
