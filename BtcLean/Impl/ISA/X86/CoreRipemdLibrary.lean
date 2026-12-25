import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Core.RipemdFinalize
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.StackReads
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The RIPEMD-160 functions called by x86-64 EvalScript

  HASH160 calls the CRIPEMD160 constructor, Write and Finalize once each.
  Their code stays outside the proof. The contract covers the single
  32-byte message of HASH160 and asks for the linked bytes.

  A call may change its receiver, its result buffer and the 4 KiB below
  the return link.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86.CoreRipemd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The three linked functions. -/
inductive Service where
  /-- CRIPEMD160::CRIPEMD160. -/
  | construct
  /-- CRIPEMD160::Write. -/
  | write
  /-- CRIPEMD160::Finalize. -/
  | finalize
  deriving DecidableEq

/-- The linked entry of each function. -/
def Service.base : Service → Word
  | .construct => coreAMD64Ripemd160CtorBase
  | .write => coreAMD64Ripemd160WriteBase
  | .finalize => coreAMD64Ripemd160FinalizeBase

/-- The linked bytes of each function. -/
def Service.code : Service → Array (BitVec 8)
  | .construct => coreAMD64Ripemd160Ctor
  | .write => coreAMD64Ripemd160Write
  | .finalize => coreAMD64Ripemd160Finalize

/-- The entry address identifies the function. -/
theorem Service.base_inj {a b : Service} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

/-- A range can be used and is not on the function's stack. -/
def Usable (permit : Word → Prop) (s : State) (a : Word) (n : Nat) : Prop :=
  UserSpan permit a n ∧ DisjointRead (s.regs 4 - 4096) 4104 a n

/-- The further conditions of each function. RDI is the receiver, RSI the
message or the result and RDX the size of the message. -/
def Service.needs (p : Permissions) (s : State) : Service → Prop
  | .construct => True
  | .write => Core.Ripemd.Initial s.mem (s.regs 7) ∧ s.regs 2 = 32 ∧
      Usable p.readable s (s.regs 6) 32 ∧ DisjointRead (s.regs 7) 96 (s.regs 6) 32
  | .finalize => Usable p.writable s (s.regs 6) 20 ∧ DisjointRead (s.regs 7) 96 (s.regs 6) 20

/-- The ranges that each function may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .finalize => [(s.regs 4 - 4096, 4096), (s.regs 7, 96), (s.regs 6, 20)]
  | _ => [(s.regs 4 - 4096, 4096), (s.regs 7, 96)]

/-- What each function computes. Write also returns the receiver. -/
def Service.effect (s t : State) : Service → Prop
  | .construct => Core.Ripemd.Initial t.mem (s.regs 7)
  | .write => Core.Ripemd.Buffered t.mem (s.regs 7) (ShaReply.argument s.mem (s.regs 6) 32) ∧
      t.regs 0 = s.regs 7
  | .finalize => ∀ bytes, Core.Ripemd.Buffered s.mem (s.regs 7) bytes →
      ShaReply.argument t.mem (s.regs 6) 20 = Ripemd160.ripemd160 bytes

/-- The contract for the three functions, selected by the program counter. -/
def library (p : Permissions) : Library where
  ready s := ∃ k : Service, s.pc = k.base ∧ SysVEntry p 4096 s ∧
    (Mapped k.base k.code s.mem ∧ UserSpan p.executable k.base k.code.size) ∧
    Usable p.readable s (s.regs 7) 96 ∧ Usable p.writable s (s.regs 7) 96 ∧ k.needs p s
  reply s t := Back s t ∧ ∀ k : Service, s.pc = k.base → Changes (k.writes s) s.mem t.mem ∧
    k.effect s t

/-- The initial receiver. -/
private def initial (m : Memory) (ctx : Word) : Memory :=
  storeLE 8 (storeLE 4 (storeLE 4 (storeLE 4 (storeLE 4 (storeLE 4 m ctx 0x67452301#64)
    (ctx + 4#64) 0xefcdab89#64) (ctx + 8#64) 0x98badcfe#64) (ctx + 12#64) 0x10325476#64)
    (ctx + 16#64) 0xc3d2e1f0#64) (ctx + 88#64) 0#64

private theorem initial_words (m : Memory) (ctx : Word) :
    Core.Ripemd.Initial (initial m ctx) ctx := by
  refine ⟨fun i => ?_, StackReads.eight _ _ _⟩
  obtain ⟨j, lt⟩ := i
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · change (readLE (initial m ctx) (ctx + 0#64) 4).truncate 32 = 0x67452301
    rw [BitVec.add_zero, initial]
    simp (disch := decide) only [StackReads.topSkips, StackReads.four]
    decide
  · change (readLE (initial m ctx) (ctx + 4#64) 4).truncate 32 = 0xefcdab89
    rw [initial]
    simp (disch := decide) only [StackReads.skip, StackReads.four]
    decide
  · change (readLE (initial m ctx) (ctx + 8#64) 4).truncate 32 = 0x98badcfe
    rw [initial]
    simp (disch := decide) only [StackReads.skip, StackReads.four]
    decide
  · change (readLE (initial m ctx) (ctx + 12#64) 4).truncate 32 = 0x10325476
    rw [initial]
    simp (disch := decide) only [StackReads.skip, StackReads.four]
    decide
  · change (readLE (initial m ctx) (ctx + 16#64) 4).truncate 32 = 0xc3d2e1f0
    rw [initial]
    simp (disch := decide) only [StackReads.skip, StackReads.four]
    decide

private theorem initial_changes (m : Memory) (ctx : Word) :
    Changes [(ctx, 96)] m (initial m ctx) := by
  unfold initial
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine StackReads.field ?_ _ (by decide)
    | with_reducible refine StackReads.fieldTop ?_ (by decide)

/-- One reply for a given final memory. -/
private def respond (s : State) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then s.regs 7
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem respond_back (s : State) (m : Memory) : Back s (respond s m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies {p : Permissions} {s : State} (h : (library p).ready s) :
    ∃ t, (library p).reply s t := by
  obtain ⟨k, pc, -, -, -, -, needs⟩ := h
  suffices ∃ m, Changes (k.writes s) s.mem m ∧ k.effect s (respond s m) by
    obtain ⟨m, writes, effect⟩ := this
    refine ⟨respond s m, respond_back s m, fun j pc' => ?_⟩
    obtain rfl := Service.base_inj (pc.symm.trans pc')
    exact ⟨writes, effect⟩
  cases k with
  | construct =>
    exact ⟨initial s.mem (s.regs 7), fun x out => initial_changes _ _ x fun r mem =>
      out r (List.mem_cons_of_mem _ mem), initial_words _ _⟩
  | write =>
    obtain ⟨init, size, -⟩ := needs
    have len : (ShaReply.argument s.mem (s.regs 6) 32).length = 32 := by simp [ShaReply.argument]
    refine ⟨Core.Ripemd.write s.mem (s.regs 7) (s.regs 6) (s.regs 2),
      Changes.framed (Core.Ripemd.writeFramed _ _ _ _) (by simp [Service.writes]),
      Core.Ripemd.written init (by rw [len, size]; rfl) len fun i lt => ?_, rfl⟩
    simp only [ShaReply.argument, List.getElem_ofFn]
  | finalize =>
    refine ⟨Core.Ripemd.finalize s.mem (s.regs 7) (s.regs 6), ?_, fun bytes prior => ?_⟩
    · have digest := Core.Sha.installFramed s.mem (s.regs 6)
        (Ripemd160.ripemd160 (Core.Ripemd.input s.mem (s.regs 7)))
      rw [Ripemd160.ripemd160_length] at digest
      exact (Changes.framed digest (by simp [Service.writes])).trans
        (Changes.framed (Core.Ripemd.finalizeFramed _ _ _) (by simp [Service.writes]))
    · have len := Ripemd160.ripemd160_length bytes
      exact ShaReply.reads (by rw [len]; rfl) (by rw [len]; decide) (prior.digest needs.2)

end BtcLean.Impl.ISA.X86.CoreRipemd
