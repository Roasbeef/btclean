import BtcLean.Impl.ISA.X86.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.X86.ExecuteSigningCount

/-!
  # The x86-64 legacy signing frame

  Checked claims:
  * The six stores occupy the reserved area or four caller argument slots.
  * The actual method decides whether the output count must be checked.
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

/-- The stack position used for child calls from calcSignatureHash. -/
def signingSP : Word := removalSP - 248

/-- The actual saved arguments before any subcall. -/
def signingSaved (u : State) : Memory :=
  let m := signingStartMem u.mem signingSP (u.regs 5) (u.regs 0)
  storeLE 4 (signingSpills m signingSP u.regs) (signingSP + 52) (signingMode (u.regs 7))

/-- The six signing stores do not affect other addresses. -/
theorem signingSaved_frame : Framed u.mem (signingSaved u) signingSP 304 := by
  unfold signingSaved signingSpills signingStartMem
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- All original arguments other than the masked mode survive to
the specified offset of the signing method. -/
structure SigningCut (u v : State) (offset : Word) : Prop where
  /-- A checked path connects the two states. -/
  trace : CheckedTrace permissions u v
  /-- Execution is at the requested offset in calcSignatureHash. -/
  pc : v.pc = btcdAMD64CalcSignatureHashBase + offset
  /-- The program still comes from removeSignature. -/
  script : v.regs 0 = u.regs 0 ∧ v.regs 3 = u.regs 3 ∧ v.regs 1 = u.regs 1
  /-- The transaction and index are unchanged. -/
  args : v.regs 6 = u.regs 6 ∧ v.regs 8 = u.regs 8
  /-- The actual caller fields have survived the prologue. -/
  caller : v.regs 4 = signingSP + 8 ∧ v.regs 5 = signingSP + 240 ∧ v.regs 14 = u.regs 14 ∧
    v.fsBase = u.fsBase ∧ v.regs 46 = u.regs 46 ∧ v.regs 47 = u.regs 47
  /-- Only the six observed stores have taken place. -/
  mem : v.mem = signingSaved u

/-- The checked prologue saves the full method separately before
testing its five-bit base type. -/
theorem LegacyHashAt.mode (entry : LegacyHashAt m body i h bytes method j t u) :
    ∃ v, SigningCut u v (if Script.Sighash.isSingle method.toUInt32 then 69 else 107) := by
  obtain ⟨mapped, ex, _⟩ := entry.code
  have write : UserSpan permissions.writable signingSP 304 := writable (by decide) (by decide)
  have g := entry.call.caller.2.2.1
  obtain ⟨_, a, start, pc, ax, bx, cx, di, si, r8, top, bp, thread, tls, lo, hi, saved⟩ :=
    signingStart (r := u.regs) (f := u.flags) (fs := u.fsBase) mapped ex write
      (by rw [g]; exact readable (by decide)) (by rw [g, entry.guard]; decide)
      (entry.call.caller.1.trans (by decide))
  rw [← entry.call.pc] at start
  obtain ⟨_, b, more, next, spill, same, fs⟩ :=
    signingSpill (f := a.flags) (fs := a.fsBase) (Eval.preserve start mapped ex) ex write top
  rw [← pc] at more
  obtain ⟨_, v, tail, done, mem, regs, seg⟩ :=
    signingTest (f := b.flags) (fs := b.fsBase) (r := b.regs)
      (Eval.preserve (start.trans more) mapped ex) ex write
      (by rw [same, top]) (by rw [same, di]; exact entry.call.args.1)
  rw [← next] at tail
  refine ⟨v, (start.trans more).trans tail, done, ?_, ?_, ?_, ?_⟩
  · rw [regs, same]; exact ⟨ax, bx, cx⟩
  · rw [regs, same]; exact ⟨si, r8⟩
  · rw [regs, same]; exact ⟨top, bp, thread, seg.trans (fs.trans tls), lo, hi⟩
  rw [mem, same, di, spill, saved, signingSaved, signingSpills, signingSpills, di, si, r8]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
