import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.Direction

/-!
  # The x86-64 SignatureHash frame on the BIP143 path

  The routine keeps 792 bytes of locals and saved registers above its
  stack pointer. Its calls push a link and use 4 KiB below it. All of
  the writes before the result is stored fall in this one block, at
  fixed distances from the stack pointer.

  Checked claims:
  * Distances in the block decide which reads survive which writes.
  * A caller range outside the block survives every write inside it.
  * No write inside the block changes linked code.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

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

/-- Ranges at fixed distances from the stack pointer. -/
def spots (sp : Word) (os : List (Word × Nat)) : List (Word × Nat) :=
  os.map fun r => (sp + r.1, r.2)

/-- Every offset range lies in the block of 4,896 bytes that starts
4,104 bytes under the stack pointer. -/
def Within (os : List (Word × Nat)) : Prop :=
  ∀ r ∈ os, (r.1 + 4104#64).toNat + r.2 ≤ 4896

instance (os : List (Word × Nat)) : Decidable (Within os) :=
  inferInstanceAs (Decidable (∀ r ∈ os, (r.1 + 4104#64).toNat + r.2 ≤ 4896))

/-- A caller range overlaps no byte of the block. -/
def Away (sp a : Word) (n : Nat) : Prop := DisjointRead (sp + below.1) 4896 a n

variable {p : Permissions} {sp a : Word} {os qs : List (Word × Nat)} {m heap : Memory} {n : Nat}

/-- The start of an offset range measured from the bottom of the block. -/
private theorem rebase (sp o : Word) :
    sp + below.1 + BitVec.ofNat 64 (o + 4104#64).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm o, ← BitVec.add_assoc]
  change (0 : Word) + o = o
  exact BitVec.zero_add o

/-- A caller range is clear of all ranges inside the block. -/
theorem Away.clear (h : Away sp a n) (fit : Within os) : Clear (spots sp os) a n := by
  intro r mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := h.storeField (o.1 + 4104#64).toNat o.2 (fit o inside)
  rwa [rebase] at this

/-- Two offset ranges are disjoint for every stack pointer when their
offsets are. -/
theorem clearSpot (sp o : Word) (n : Nat)
    (h : ∀ r ∈ os, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) :
    Clear (spots sp os) (sp + o) n := by
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact DisjointRead.atOffsets sp (h q inside)

/-- A bound on the changed ranges can be weakened by comparing offsets. -/
theorem spots_mono (h : Changes (spots sp os) m heap) (sub : ∀ r ∈ os, r ∈ qs) :
    Changes (spots sp qs) m heap := by
  refine h.mono fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨o, sub o inside, rfl⟩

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
    (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4896) :
    UserSpan permit (sp + o) n := by
  have := h.field (o + 4104#64).toNat n fit
  rwa [rebase] at this

/-- A range in the block is readable. -/
theorem Env.load (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o + 4104#64).toNat + n ≤ 4896) : UserSpan p.readable (sp + o) n :=
  span h.read o n fit

/-- A range in the block is writable. -/
theorem Env.store (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o + 4104#64).toNat + n ≤ 4896) : UserSpan p.writable (sp + o) n :=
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
