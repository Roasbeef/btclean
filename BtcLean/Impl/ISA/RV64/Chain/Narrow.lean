import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # Functions that write to their stack only

  The theorems about functions that only read a script ask that no code may
  write the script. A caller may have built the script itself, on its own stack
  or in a block of the allocator. For the time of the call it can give up the
  right to write anything but the stack of the function. A run with fewer
  rights is also a run with all of them.

  Checked claims:
  * `leads_narrow`: the conclusion of a run in which only the range `S` can be
    written holds in the program.
  * `Host.narrow`: the surroundings are the same with fewer rights.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open Wide

variable {p q : Permissions} {lib part : Library} {S r : Word × Nat} {cell : Word} {m : Memory}
  {s t : State} {post : State → Prop} {al : Nat}

/-- The rights without those to write outside the range `S`. -/
def _root_.BtcLean.Impl.ISA.RV64.Permissions.only (p : Permissions) (S : Word × Nat) :
    Permissions where
  executable := p.executable
  readable := p.readable
  writable x := p.writable x ∧ Hits S x
  protectedCode x ex own := p.protectedCode x ex own.1

/-- Every right in `q` is a right in `p`. -/
structure Within (q p : Permissions) : Prop where
  /-- Code. -/
  executable : ∀ x, q.executable x → p.executable x
  /-- Loads. -/
  readable : ∀ x, q.readable x → p.readable x
  /-- Stores. -/
  writable : ∀ x, q.writable x → p.writable x

/-- Fewer rights. -/
theorem only_within : Within (p.only S) p := ⟨fun _ h => h, fun _ h => h, fun _ h => h.1⟩

private theorem span {P Q : Word → Prop} (le : ∀ x, P x → Q x) {a : Word} {n : Nat}
    (h : Span P a n) : Span Q a n := ⟨h.1, fun i lt => le _ (h.2 i lt)⟩

private theorem access {P Q : Word → Prop} (le : ∀ x, P x → Q x) {a : Word} {n : Nat}
    (h : DataAccess P a n) : DataAccess Q a n := ⟨h.1, span le h.2⟩

/-- A step with fewer rights is a step. -/
theorem Within.step (le : Within q p) (h : Step q s t) : Step p s t := by
  rcases h with ⟨even, op, n, dec, ex, ok, run⟩ | ⟨even, op, n, dec, ex, ok, run⟩
  · refine .inl ⟨even, op, n, dec, span le.executable ex, ?_, run⟩
    cases op <;> simp only [Allowed] at ok ⊢ <;>
      first
        | trivial
        | exact access le.readable ok
        | exact access le.writable ok
  · refine .inr ⟨even, op, n, dec, span le.executable ex, ?_, run⟩
    cases op <;> simp only [Wide.Allowed] at ok ⊢ <;>
      first
        | trivial
        | exact access le.readable ok
        | exact access le.writable ok
        | exact ⟨access le.readable ok.1, access le.writable ok.2⟩
        | exact ⟨ok.1, ok.2.1, access le.writable ok.2.2⟩

/-- A run with fewer rights and a part of the library is a run. -/
theorem Within.leads (le : Within q p) (cover : lib.Covers part) (h : Leads q part s post) :
    Leads p lib s post := by
  refine h (Leads p lib · post) (fun _ done => .done done) (fun u v path next => ?_) ?_
  · induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact next
    | head one _ ih => exact .step (le.step one) ih
  · intro u ready _ next
    obtain ⟨admitted, answer, allowed⟩ := cover u ready
    exact .call admitted answer fun t reply => next t (allowed t reply)

/-- The byte functions under fewer rights. -/
theorem Within.bytes (le : Within q p) (cover : lib.Covers (byteLibrary p)) :
    lib.Covers (byteLibrary q) := by
  rintro s ⟨⟨aligned, link, read, write⟩, kind⟩
  refine cover s ⟨⟨aligned, link, span le.readable read, span le.writable write⟩, ?_⟩
  rcases kind with ⟨at_, ⟨src, dst, one, two⟩, gap⟩ | ⟨at_, dst, one⟩
  · exact .inl ⟨at_, ⟨span le.readable src, span le.writable dst, one, two⟩, gap⟩
  · exact .inr ⟨at_, span le.writable dst, one⟩

/-- A reply of a byte function changes writable bytes only. -/
theorem byteLibrary_frozen (ready : (byteLibrary p).ready s) (reply : (byteLibrary p).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨⟨-, -, -, stack⟩, kind⟩ := ready
  have frozen {a : Word} {n : Nat} (own : Span p.writable a n)
      (h : Changes [(a, n), (s.regs 2 - 4096#64, 4096)] s.mem t.mem) : Frozen p s.mem t.mem := by
    intro x fixed
    refine h x fun q mem => Nat.not_lt.mp fun hit => ?_
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := q) hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fixed (own.2 i lt)
    · exact fixed (stack.2 i lt)
  rcases kind with ⟨at_, ⟨-, dst, -, -⟩, -⟩ | ⟨at_, dst, -⟩
  · exact frozen dst (reply.2.1 at_).1
  · exact frozen dst (reply.2.2 at_).1

/-- The surroundings with fewer rights. -/
theorem Host.narrow (h : Host p lib cell m) :
    Host (p.only S) (byteLibrary (p.only S)) cell m where
  slot := h.slot
  slotFixed x hit own := h.slotFixed x hit own.1
  slotValue := h.slotValue
  guard := h.guard
  guardFixed x hit own := h.guardFixed x hit own.1
  keep _ _ := byteLibrary_frozen
  bytes := .refl (byteLibrary_live _)
  null := h.null

/-- The conclusion of a run that writes only the range `S`. -/
theorem leads_narrow (host : Host p lib cell m)
    (h : Leads (p.only S) (byteLibrary (p.only S)) s post) : Leads p lib s post :=
  only_within.leads (only_within.bytes host.bytes) h

/-- The code is the same. -/
theorem linked_narrow {ι : Type} {image : ι → CodeImage} (h : Linked p image m) :
    Linked (p.only S) image m := fun i => h i

/-- The range `S` is still the stack of the function. -/
theorem owned_narrow (h : Owned p.readable p.writable al S) :
    Owned (p.only S).readable (p.only S).writable al S :=
  ⟨h.toShown, h.write.1, fun i lt => ⟨h.write.2 i lt, hits_offset lt⟩⟩

/-- Every other range is fixed. -/
theorem fixed_narrow (gap : Apart S r) : Fixed (p.only S).writable r := fun x hit own =>
  gap x own.2 hit

end BtcLean.Impl.ISA.RV64.Chain
