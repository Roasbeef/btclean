import BtcLean.Impl.ISA.X86.VerifyUnlockShaInitial

/-!
  # The x86-64 Core hash service boundary

  The response models a successful SysV library call with 4 KiB
  of private stack space below the link. This is an explicit service
  contract. The checked code establishes the caller's permissions.

  Checked claims:
  * The scratch area fits and excludes the return address.
  * Every possible scratch image gives the same link, stack pointer,
    direction flag and callee-saved values used by the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

/-- The private bytes immediately below the incoming return link.
The model allows every byte in this area to change. -/
def scratchAt (top : Word) : Word := top - 4096

/-- Replace the service's entire scratch area by the supplied memory. -/
def scratchResult (m scratch : Memory) (top : Word) : Memory :=
  fun x => if (x - scratchAt top).toNat < 4096 then scratch x else m x

/-- Every read outside the callee's private space survives. -/
theorem scratchFrame (m scratch : Memory) (top : Word) :
    Framed m (scratchResult m scratch top) (scratchAt top) 4096 := by
  intro a n gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun i hi => gap i (by omega))]
    simp only [scratchResult, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- A modeled library return pops the actual link, restores the SysV
registers and permits arbitrary callee scratch contents. -/
def hashReturn (s : State) (value : Word) (m scratch : Memory) : State :=
  { VerifyWitness.resume s value with mem := scratchResult m scratch (s.regs 4) }

/-- At this service entry the caller supplies a readable link, aligned
stack, clear DF and a separate, readable and writable 4 KiB scratch area. -/
def LibraryEntry (call : State) (link : Word) : Prop :=
  call.regs 4 = sp - 8 ∧ (call.regs 4).toNat % 16 = 8 ∧ call.directionFlag = false ∧
    UserSpan permissions.readable (call.regs 4) 8 ∧
    readLE call.mem (call.regs 4) 8 = link ∧ link.toNat < 2 ^ 47 ∧
    UserSpan permissions.readable (scratchAt (call.regs 4)) 4096 ∧
    UserSpan permissions.writable (scratchAt (call.regs 4)) 4096 ∧
    DisjointRead (scratchAt (call.regs 4)) 4096 (call.regs 4) 8

/-- At the concrete interpreter stack pointer, the scratch area lies
entirely below the pushed link and within writable caller memory. -/
theorem libraryEntry {link : Word} (top : call.regs 4 = sp - 8)
    (df : call.directionFlag = false) (slot : readLE call.mem (sp - 8) 8 = link)
    (user : link.toNat < 2 ^ 47) : LibraryEntry call link := by
  unfold LibraryEntry
  rw [top]
  exact ⟨rfl, by decide, df, readable (by decide), slot, user, readable (by decide),
    writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩

/-- The reply preserves the callee-saved registers used by the
interpreter and obeys the supplied return link. -/
theorem LibraryEntry.resumed {link value : Word} (h : LibraryEntry call link)
    (m scratch : Memory) :
    let t := hashReturn call value m scratch
    t.pc = link ∧ t.regs 4 = sp ∧ t.fsBase = call.fsBase ∧ t.directionFlag = false ∧
      t.regs 3 = call.regs 3 ∧ t.regs 5 = call.regs 5 ∧ t.regs 12 = call.regs 12 ∧
      t.regs 13 = call.regs 13 ∧ t.regs 14 = call.regs 14 ∧ t.regs 0 = value ∧
      Framed m t.mem (scratchAt (sp - 8)) 4096 := by
  have kept := scratchFrame m scratch (call.regs 4)
  refine ⟨h.2.2.2.2.1, ?_, rfl, (VerifyWitness.resume_direction call value).1,
    rfl, rfl, rfl, rfl, rfl, rfl, by rw [← h.1]; exact kept⟩
  change call.regs 4 + 8 = sp
  rw [h.1, BitVec.sub_add_cancel]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
