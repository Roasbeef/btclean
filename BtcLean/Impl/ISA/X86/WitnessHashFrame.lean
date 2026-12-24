import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.Direction

/-!
  # The x86-64 SignatureHash frame on the BIP143 path

  The routine keeps 792 bytes of locals and saved registers above its
  stack pointer. Its calls push a link and use 4 KiB below it. All of
  the writes before the result is stored fall in this one block, at
  fixed distances from the stack pointer.

  Checked claims:
  * Every offset range in the block can be read and written.
  * No write inside the block changes linked code.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

export StackBlock (spots clearSpot spots_mono spots_cover spots_block spotStore)

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The linked address of SignatureHash. -/
abbrev here : Word := coreAMD64SignatureHashBase

/-- The stack below the routine's frame, written by its calls. The
offset is -4104 from the stack pointer. -/
def below : Word × Nat := (18446744073709547512#64, 4104)

/-- The stack block of one call: the range used by its calls and the
792 bytes of its frame. -/
abbrev zone : Word × Nat := (below.1, 4896)

/-- Every offset range lies in the stack block. -/
abbrev Within (os : List (Word × Nat)) : Prop := StackBlock.Within zone os

/-- A caller range overlaps no byte of the stack block. -/
abbrev Away (sp a : Word) (n : Nat) : Prop := StackBlock.Away zone sp a n

/-- A readable caller range outside the stack block. -/
abbrev Foreign (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  StackBlock.Foreign (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp a n

variable {p : Permissions} {sp a : Word} {os qs : List (Word × Nat)} {m heap : Memory} {n : Nat}

/-- A writable range contains no executable byte. -/
theorem codeAway {a b : Word} {n k : Nat} (write : UserSpan p.writable a n)
    (text : UserSpan p.executable b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- The mapped code, permissions and alignment for one call. -/
structure Env (p : Permissions) (sp : Word) (m : Memory) : Prop where
  /-- SignatureHash is mapped and executable. -/
  text : Mapped here coreAMD64SignatureHash m ∧
    UserSpan p.executable here coreAMD64SignatureHash.size
  /-- So is each service that it calls. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The stack pointer has SysV alignment. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole block is readable. -/
  read : UserSpan p.readable (sp + below.1) 4896
  /-- The whole block is writable. -/
  write : UserSpan p.writable (sp + below.1) 4896

private theorem span {permit : Word → Prop} (h : UserSpan permit (sp + below.1) 4896)
    (o : Word) (n : Nat) (fit : (o - below.1).toNat + n ≤ 4896) :
    UserSpan permit (sp + o) n := by
  have := h.field (o - below.1).toNat n fit
  rwa [StackBlock.rebase zone] at this

/-- A range in the block is readable. -/
theorem Env.load (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ 4896) : UserSpan p.readable (sp + o) n :=
  span h.read o n fit

/-- A range in the block is writable. -/
theorem Env.store (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ 4896) : UserSpan p.writable (sp + o) n :=
  span h.write o n fit

/-- The pushed link lies eight bytes under the stack pointer. -/
theorem link_eq (sp : Word) : sp - 8 = sp + 18446744073709551608#64 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- The slot for a pushed link is writable. -/
theorem Env.push (h : Env p sp m) : UserSpan p.writable (sp - 8) 8 :=
  link_eq sp ▸ h.store 18446744073709551608#64 8 (by decide)

/-- All linked code survives writes confined to writable ranges. -/
theorem Env.after {rs : List (Word × Nat)} (h : Env p sp m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Env p sp heap := by
  have apart {b : Word} {k : Nat} (ex : UserSpan p.executable b k) : Clear rs b k :=
    fun r mem => codeAway (own r mem) ex
  exact ⟨⟨keep.mapped (apart h.text.2) h.text.1, h.text.2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2) (h.services k).1, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- Writes at offsets inside the block preserve all linked code. -/
theorem Env.within (h : Env p sp m) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Env p sp heap := by
  refine h.after keep fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact h.store o.1 o.2 (fit o inside)

/-- A checked path preserves all linked code. -/
theorem Env.trace {s t : State} (h : Env p sp s.mem) (path : CheckedTrace p s t) :
    Env p sp t.mem := by
  have keep {b : Word} {code : Array (BitVec 8)} (image : Mapped b code s.mem)
      (ex : UserSpan p.executable b code.size) : Mapped b code t.mem :=
    fun i lt => (path.frame (p.protectedCode _ (ex.2 i lt).2)).trans (image i lt)
  exact ⟨⟨keep h.text.1 h.text.2, h.text.2⟩,
    fun k => ⟨keep (h.services k).1 (h.services k).2, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- An aligned vector slot stays aligned at each offset used here. -/
theorem Env.vector (h : Env p sp m) (o : Word) (even : o.toNat % 16 = 0) :
    (sp + o).toNat % 16 = 0 := by
  have := h.aligned
  rw [BitVec.toNat_add]
  omega

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
