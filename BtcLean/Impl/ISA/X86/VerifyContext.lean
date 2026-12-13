import BtcLean.Impl.ISA.X86.VerifyFrame

/-!
  # x86-64 verifier and interpreter entry conditions

  Code has execute permission and cannot change on a checked trace.
  Each initialized static guard and the thread canary lie outside
  the verifier's writable regions.

  Checked claims:
  * The same permissions, initialized guards and TLS value are
    available after writes covered by the combined footprint.
  * Either representation of the empty spent script stays empty
    across the input script call.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {s t : State}
  {base bias sp fs canary err a : Word}

/-- A readable, initialized guard outside the combined footprint. -/
def Guard (p : Permissions) (m : Memory) (sp err a : Word) : Prop :=
  UserSpan p.readable a 1 ∧ Outside sp err a 1 ∧ (readLE m a 1).truncate 8 ≠ 0

/-- The pinned text, frames, TLS and initialized interpreter statics
needed across both calls. -/
structure Context (p : Permissions) (m : Memory) (bias sp fs err canary : Word) : Prop where
  /-- The verifier prefix is loaded at the linked address. -/
  text : Mapped (bias + coreAMD64VerifyScriptBase) part m
  /-- Fetches in the verifier prefix are permitted. -/
  exec : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) part.size
  /-- The combined stack avoids the verifier prefix. -/
  safe : DisjointRead sp 2632 (bias + coreAMD64VerifyScriptBase) part.size
  /-- Both frames are readable. -/
  read : UserSpan p.readable sp 2632
  /-- Both frames are writable. -/
  write : UserSpan p.writable sp 2632
  /-- The interpreter stack starts at a sixteen-byte boundary. -/
  aligned : sp.toNat % 16 = 0
  /-- The optional error field is separate from both frames. -/
  status : Status p sp err
  /-- The TLS canary can be read. -/
  tls : UserSpan p.readable (fs + 40) 8
  /-- Neither function writes the TLS canary. -/
  away : Outside sp err (fs + 40) 8
  /-- The TLS canary agrees with the value saved by the caller. -/
  value : readLE m (fs + 40) 8 = canary
  /-- The full interpreter is mapped at the corresponding address. -/
  interp : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript m
  /-- All interpreter bytes are executable. -/
  fetch : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The stack avoids the interpreter. -/
  apart : DisjointRead sp 2632 (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The static zero is initialized. -/
  zero : Guard p m sp err (bias + coreAMD64ZeroGuard)
  /-- The static one is initialized. -/
  one : Guard p m sp err (bias + coreAMD64OneGuard)
  /-- The static false vector is initialized. -/
  no : Guard p m sp err (bias + coreAMD64FalseGuard)
  /-- The static true vector is initialized. -/
  yes : Guard p m sp err (bias + coreAMD64TrueGuard)

private theorem Guard.after (h : Guard p m sp err a)
    (same : Preserved sp err m heap) : Guard p heap sp err a := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [same _ _ h.2.1]
  exact h.2.2

/-- Checked execution within the combined footprint preserves the
context for the next call. -/
theorem Context.after (ctx : Context p s.mem bias sp fs err canary)
    (path : CheckedTrace p s t) (same : Preserved sp err s.mem t.mem) :
    Context p t.mem bias sp fs err canary :=
  ⟨Eval.preserve path ctx.text ctx.exec, ctx.exec, ctx.safe, ctx.read, ctx.write,
    ctx.aligned, ctx.status, ctx.tls, ctx.away, (same _ _ ctx.away).trans ctx.value,
    Eval.preserve path ctx.interp ctx.fetch, ctx.fetch, ctx.apart,
    ctx.zero.after same, ctx.one.after same, ctx.no.after same, ctx.yes.after same⟩

private theorem Guard.warm (h : Guard p m sp err a) : Eval.Initialized p m sp a :=
  ⟨h.1, stackPrefix h.2.1.1 (by decide), h.2.2⟩

/-- All four interpreter guard addresses follow from the common load bias. -/
theorem Context.warm (ctx : Context p m bias sp fs err canary) :
    Eval.Warm p m (bias + coreAMD64EvalScriptBase) sp := by
  obtain ⟨z, o, n, y⟩ := Eval.guard_locations bias
  refine ⟨ctx.interp, ctx.fetch, stackPrefix ctx.apart (by decide), ?_, ?_, ?_, ?_⟩
  · rw [z]
    exact ctx.zero.warm
  · rw [o]
    exact ctx.one.warm
  · rw [n]
    exact ctx.no.warm
  · rw [y]
    exact ctx.yes.warm

/-- The actual interpreter target is a canonical executable address. -/
theorem Context.target (ctx : Context p m bias sp fs err canary) :
    (bias + coreAMD64VerifyScriptBase + -27984).toNat < 2 ^ 47 := by
  rw [eval_location]
  have len : 0 < coreAMD64EvalScript.size := by decide +kernel
  have pc := (ctx.fetch.2 0 len).1
  rw [BitVec.add_zero] at pc
  exact pc

/-- The encoded size remains readable across the calls. External
storage also supplies a readable pointer outside the child frame. -/
def EmptyScript (p : Permissions) (m : Memory) (sp err script : Word) : Prop :=
  Eval.Empty p m sp script ∧ Outside sp err (script + 28) 4

/-- An empty script remains empty when the combined footprint is respected. -/
theorem EmptyScript.after (empty : EmptyScript p m sp err a)
    (same : Preserved sp err m heap) : EmptyScript p heap sp err a := by
  obtain ⟨⟨access, safe, repr⟩, outside⟩ := empty
  refine ⟨⟨access, safe, ?_⟩, outside⟩
  rw [same _ _ outside]
  exact repr

/-- The callee uses the lower part of the combined stack. -/
theorem child_access {permit : Word → Prop} (all : UserSpan permit sp 2632) :
    UserSpan permit sp 1848 := by
  simpa using all.field 0 1848 (by decide)

end BtcLean.Impl.ISA.X86.Verify
