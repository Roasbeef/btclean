import BtcLean.Impl.ISA.RV64.Chain.SealedRun
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Sealed

/-!
  # Runs that do not write sealed bytes on x86-64

  A proof about a function can assume that some bytes are never written. The same
  run is then also a run of the program that may write these bytes. So functions that
  only read an object can use its description after the program has built it.

  Checked claims:
  * `step_within`: a step with fewer rights is a step.
  * `leads_unsealed`: a run without stores to the sealed bytes is a run.
  * `Host.sealed`, `sealed_bytes`, `linked_sealed`: the surroundings are the same for
    such a run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.RV64.Chain (Within changes_frozen sealed_within)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p q : Permissions} {lib inner : Library} {S : List (Word × Nat)} {s t : State}
  {post : State → Prop} {m heap : Memory} {fs : Word} {k len : Nat} {a : Operand} {al : Bool}

private theorem span {P Q : Word → Prop} {a : Word} {n : Nat} (le : ∀ x, P x → Q x)
    (h : Span P a n) : Span Q a n := ⟨h.1, fun i lt => le _ (h.2 i lt)⟩

private theorem reaches {P Q : Word → Prop} (le : ∀ x, P x → Q x) (h : Wide.Reaches P s k a) :
    Wide.Reaches Q s k a := by
  cases a <;> first | trivial | exact span le h

private theorem vector {P Q : Word → Prop} (le : ∀ x, P x → Q x) (h : Wide.Vector P s al a) :
    Wide.Vector Q s al a := by
  cases a <;> first | trivial | skip
  all_goals
    simp only [Wide.Vector] at h ⊢
    split <;> rename_i same <;> simp only [same] at h
    · exact ⟨h.1, h.2.1, fun i lt => le _ (h.2.2 i lt)⟩
    · exact span le h

private theorem allowed (read : ∀ x, reads q x → reads p x) (write : ∀ x, writes q x → writes p x)
    {op : Wide.Instruction} (h : Wide.Allowed q len s op) : Wide.Allowed p len s op := by
  cases op <;> simp only [Wide.Allowed, Modifies, Pushes] at h ⊢ <;> first
    | trivial
    | exact reaches read h
    | exact reaches write h
    | exact span read h
    | exact span write h
    | exact vector read h
    | exact ⟨reaches read h.1, reaches read h.2⟩
    | exact ⟨reaches read h.1, reaches write h.2⟩
    | exact ⟨reaches read h.1, span write h.2⟩
    | exact ⟨span read h.1, span write h.2⟩
    | exact ⟨vector read h.1, vector write h.2⟩
    | skip
  split at h <;> first
    | exact ⟨reaches read h.1, reaches read h.2⟩
    | exact ⟨⟨reaches read h.1.1, reaches write h.1.2⟩, reaches read h.2⟩

private theorem permitted {P Q : Word → Prop} (le : ∀ x, P x → Q x)
    (h : Operand.permitted P s k a) : Operand.permitted Q s k a := by
  have both : ∀ x, x.toNat < 2 ^ 47 ∧ P x → x.toNat < 2 ^ 47 ∧ Q x := fun x h => ⟨h.1, le x h.2⟩
  cases a <;> first | trivial | exact span both h

private theorem small_allowed (le : Within q p) {op : X86.Instruction}
    (h : X86.Allowed q s len op) : X86.Allowed p s len op := by
  have read : ∀ x, x.toNat < 2 ^ 47 ∧ q.readable x → x.toNat < 2 ^ 47 ∧ p.readable x :=
    fun x h => ⟨h.1, le.readable x h.2⟩
  have write : ∀ x, x.toNat < 2 ^ 47 ∧ q.writable x → x.toNat < 2 ^ 47 ∧ p.writable x :=
    fun x h => ⟨h.1, le.writable x h.2⟩
  cases op <;> simp only [X86.Allowed, Operand.modify] at h ⊢ <;> first
    | trivial
    | exact permitted le.readable h
    | exact permitted le.writable h
    | exact span read h
    | exact span write h
    | exact ⟨h.1, span read h.2⟩
    | exact ⟨permitted le.readable h.1, permitted le.readable h.2⟩
    | exact ⟨permitted le.readable h.1, permitted le.writable h.2⟩
    | exact ⟨permitted le.readable h.1, permitted le.readable h.2.1, permitted le.writable h.2.2⟩
    | exact ⟨span read h.1, span write h.2⟩

/-- A step with fewer rights is a step. -/
theorem step_within (le : Within q p) (h : Step q s t) : Step p s t := by
  rcases h with ⟨op, n, dec, some, ex, ok, run⟩ | ⟨op, n, dec, some, few, ex, ok, run⟩
  · exact .inl ⟨op, n, dec, some, span (fun x h => ⟨h.1, le.executable x h.2⟩) ex,
      small_allowed le ok, run⟩
  · exact .inr ⟨op, n, dec, some, few, span (fun x h => ⟨h.1, le.executable x h.2⟩) ex,
      allowed (fun x h => ⟨h.1, le.readable x h.2⟩) (fun x h => ⟨h.1, le.writable x h.2⟩) ok, run⟩

/-- The calls whose replies keep the sealed bytes. -/
def sealedLibrary (lib : Library) (p : Permissions) (S : List (Word × Nat)) : Library where
  ready s := lib.ready s ∧ ∀ t, lib.reply s t → Frozen (user (p.sealed S)) s.mem t.mem
  reply := lib.reply

/-- A run without stores to the sealed bytes is a run. -/
theorem leads_unsealed (h : Leads (p.sealed S) (sealedLibrary lib p S) s post) :
    Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Relation.ReflTransGen.mono
      (fun _ _ => step_within sealed_within) _ _ path))
    fun _ ready some => .call ready.1 some

/-- Bytes that the run does not write are bytes that a sealed run does not write. -/
theorem frozen_unsealed (h : Frozen (user (p.sealed S)) m heap) : Frozen (user p) m heap :=
  fun x no => h x fun yes => no ⟨yes.1, yes.2.1⟩

/-- A part of the library that keeps the sealed bytes is available in a sealed run. -/
theorem covers_sealed (cover : lib.Covers inner)
    (keep : ∀ s t, inner.ready s → inner.reply s t → Frozen (user (p.sealed S)) s.mem t.mem) :
    (sealedLibrary lib p S).Covers inner := fun s ready => by
  obtain ⟨yes, live, allowed⟩ := cover s ready
  exact ⟨⟨yes, fun t reply => keep s t ready (allowed t reply)⟩, live, allowed⟩

/-- `memcpy`, `memmove` and `memset` in a sealed run. -/
theorem sealed_bytes (cover : lib.Covers (byteLibrary p)) :
    (sealedLibrary lib p S).Covers (byteLibrary (p.sealed S)) := by
  have weak (x : Word) (h : writes (p.sealed S) x) : writes p x := ⟨h.1, h.2.1⟩
  refine covers_sealed (fun s ready => ?_) fun s t ⟨⟨_, _, _, _, stack⟩, target, which⟩ reply => ?_
  · obtain ⟨⟨one, two, three, four, five⟩, target, which⟩ := ready
    exact cover s ⟨⟨one, two, three, four, span weak five⟩, ⟨span weak target.1, target.2⟩, which⟩
  · have changes : Changes [(s.regs 7, (s.regs 2).toNat), scratch s] s.mem t.mem := by
      rcases which with ⟨at_, _⟩ | ⟨at_, _⟩ | at_
      · exact (reply.2.1 (.inl at_)).1
      · exact (reply.2.1 (.inr at_)).1
      · exact (reply.2.2 at_).1
    exact changes_frozen changes (List.forall_mem_cons.mpr
      ⟨target.1, List.forall_mem_singleton.mpr stack⟩)

/-- The guard and the library in a sealed run. -/
theorem Host.sealed (host : Host p lib fs) : Host (p.sealed S) (sealedLibrary lib p S) fs where
  guard := host.guard
  guardFixed x hit write := host.guardFixed x hit ⟨write.1, write.2.1⟩
  keep _ t ready reply := ready.2 t reply
  bytes := sealed_bytes host.bytes
  null := host.null

/-- The code in a sealed run. -/
theorem linked_sealed {ι : Type} {images : ι → CodeImage} (code : Linked p images m) :
    Linked (p.sealed S) images m := fun i => code i

end BtcLean.Impl.ISA.X86.Chain
