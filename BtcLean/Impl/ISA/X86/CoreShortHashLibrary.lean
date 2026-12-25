import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSha1Images
import BtcLean.Impl.ISA.Core.ShortHashState
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The SHA-1 and RIPEMD-160 functions called by x86-64 EvalScript

  The hash opcodes call the constructor, Write and Finalize once each. The
  code of these functions stays outside the proof. The contract covers one
  message of any length and asks for the linked bytes.

  A call may change its receiver, its result buffer and the 4 KiB below
  the return link.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Holds)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The three methods of each class. -/
inductive Service where
  /-- The constructor. -/
  | construct
  /-- Write. -/
  | write
  /-- Finalize. -/
  | finalize
  deriving DecidableEq

/-- The linked entry of each function. -/
def Service.base : Service → ShortHash → Word
  | .construct, .ripemd160 => coreAMD64Ripemd160CtorBase
  | .write, .ripemd160 => coreAMD64Ripemd160WriteBase
  | .finalize, .ripemd160 => coreAMD64Ripemd160FinalizeBase
  | .construct, .sha1 => coreAMD64Sha1CtorBase
  | .write, .sha1 => coreAMD64Sha1WriteBase
  | .finalize, .sha1 => coreAMD64Sha1FinalizeBase

/-- The linked bytes of each function. -/
def Service.code : Service → ShortHash → Array (BitVec 8)
  | .construct, .ripemd160 => coreAMD64Ripemd160Ctor
  | .write, .ripemd160 => coreAMD64Ripemd160Write
  | .finalize, .ripemd160 => coreAMD64Ripemd160Finalize
  | .construct, .sha1 => coreAMD64Sha1Ctor
  | .write, .sha1 => coreAMD64Sha1Write
  | .finalize, .sha1 => coreAMD64Sha1Finalize

/-- The entry address identifies the function. -/
theorem Service.base_inj {a b : Service} {h g : ShortHash} (eq : a.base h = b.base g) :
    a = b ∧ h = g := by
  revert eq
  cases a <;> cases h <;> cases b <;> cases g <;> decide

/-- A range can be used and is not on the function's stack. -/
def Usable (permit : Word → Prop) (s : State) (a : Word) (n : Nat) : Prop :=
  UserSpan permit a n ∧ DisjointRead (s.regs 4 - 4096) 4104 a n

/-- The further conditions of each function. RDI is the receiver, RSI the
message or the result and RDX the size of the message. Write starts on a new
receiver. -/
def Service.needs (p : Permissions) (s : State) (h : ShortHash) : Service → Prop
  | .construct => True
  | .write => Holds h s.mem (s.regs 7) [] ∧ Usable p.readable s (s.regs 6) (s.regs 2).toNat ∧
      DisjointRead (s.regs 7) 96 (s.regs 6) (s.regs 2).toNat
  | .finalize => Usable p.writable s (s.regs 6) 20 ∧ DisjointRead (s.regs 7) 96 (s.regs 6) 20

/-- The ranges that each function may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .finalize => [(s.regs 4 - 4096, 4096), (s.regs 7, 96), (s.regs 6, 20)]
  | _ => [(s.regs 4 - 4096, 4096), (s.regs 7, 96)]

/-- What each function computes. Write also returns the receiver. -/
def Service.effect (s t : State) (h : ShortHash) : Service → Prop
  | .construct => Holds h t.mem (s.regs 7) []
  | .write => Holds h t.mem (s.regs 7) (ShaReply.argument s.mem (s.regs 6) (s.regs 2)) ∧
      t.regs 0 = s.regs 7
  | .finalize => ∀ msg, Holds h s.mem (s.regs 7) msg →
      ShaReply.argument t.mem (s.regs 6) 20 = h.digest msg

/-- The contract for the six functions, selected by the program counter. -/
def library (p : Permissions) : Library where
  ready s := ∃ (k : Service) (h : ShortHash), s.pc = k.base h ∧ SysVEntry p 4096 s ∧
    (Mapped (k.base h) (k.code h) s.mem ∧ UserSpan p.executable (k.base h) (k.code h).size) ∧
    Usable p.readable s (s.regs 7) 96 ∧ Usable p.writable s (s.regs 7) 96 ∧ k.needs p s h
  reply s t := Back s t ∧ ∀ (k : Service) (h : ShortHash), s.pc = k.base h →
    Changes (k.writes s) s.mem t.mem ∧ k.effect s t h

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
theorem library_replies {p : Permissions} {s : State} (ready : (library p).ready s) :
    ∃ t, (library p).reply s t := by
  obtain ⟨k, h, pc, -, -, -, -, needs⟩ := ready
  suffices ∃ m, Changes (k.writes s) s.mem m ∧ k.effect s (respond s m) h by
    obtain ⟨m, writes, effect⟩ := this
    refine ⟨respond s m, respond_back s m, fun j g pc' => ?_⟩
    obtain ⟨rfl, rfl⟩ := Service.base_inj (pc.symm.trans pc')
    exact ⟨writes, effect⟩
  have fresh (msg : List UInt8) : Changes [(s.regs 4 - 4096, 4096), (s.regs 7, 96)] s.mem
      (h.publish s.mem (s.regs 7) msg) :=
    (h.publish_changes _ _ _).mono fun _ mem => List.mem_cons_of_mem _ mem
  cases k with
  | construct => exact ⟨_, fresh [], h.publish_holds _ _ (by decide)⟩
  | write =>
    refine ⟨_, fresh _, h.publish_holds _ _ ?_, rfl⟩
    rw [ShaReply.argument, List.length_ofFn]
    exact (s.regs 2).isLt
  | finalize =>
    classical
    by_cases held : ∃ msg, Holds h s.mem (s.regs 7) msg
    · obtain ⟨msg, held⟩ := held
      have len := h.digest_length msg
      have digest := Core.Sha.installFramed s.mem (s.regs 6) (h.digest msg)
      rw [len] at digest
      refine ⟨_, Changes.framed digest (by simp [Service.writes]), fun other held' => ?_⟩
      rw [← held.digest_eq held']
      exact ShaReply.reads (by rw [len]; rfl) (by rw [len]; decide)
        (Core.Sha.installed _ _ (by rw [len]; decide))
    · exact ⟨s.mem, .refl, fun msg held' => absurd ⟨msg, held'⟩ held⟩

end BtcLean.Impl.ISA.X86.CoreShortHash
