import BtcLean.Impl.ISA.RV64.Memmove
import BtcLean.Impl.ISA.RV64.GetOpRuntime

/-!
  # A resolved memmove call from the RV64 stack copy

  The copy constructor calls memmove for two or more bytes. The
  populated source and the caller's saved words remain live. Only
  the destination and non-live bytes may change. This contract
  covers a fresh destination separate from the source.

  Checked claims:
  * After fetching the linked PLT stub the library receives the
    exact arguments and return address.
  * A response under the contract returns the destination, copies
    every source byte and preserves the live bytes and ABI registers.
-/

namespace BtcLean.Impl.ISA.RV64.Memmove

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The loader has resolved the checked jump slot to an even library address. -/
def Resolved (p : Permissions) (bias fn : Word) (m : Memory) : Prop :=
  Text.Mapped (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT m ∧
  TextAccess p (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
  DataAccess p.readable (bias + coreRV64MemmoveSlot) 8 ∧
  readLE m (bias + coreRV64MemmoveSlot) 8 = fn ∧ fn &&& ~~~1 = fn

/-- The reached library call reads a live source and writes a separate
destination for a legal nontrivial Script push. -/
def Request (p : Permissions) (live : Word → Prop) (fn : Word) (n : Nat) (s : State) : Prop :=
  s.pc = fn ∧ fn &&& ~~~1 = fn ∧ s.regs 1 &&& ~~~1 = s.regs 1 ∧
  (s.regs 2).toNat % 16 = 0 ∧ 1 < n ∧ n ≤ 520 ∧ s.regs 12 = word n ∧
  Span p.readable (s.regs 11) n ∧ Span live (s.regs 11) n ∧
  Span p.writable (s.regs 10) n ∧ Span (fun a => ¬live a) (s.regs 10) n

/-- Every written byte equals its original source byte. The library
returns the destination and preserves live memory and saved registers. -/
def Moved (live : Word → Prop) (n : Nat) (s t : State) : Prop :=
  GetOp.Resumes live s t ∧ t.regs 10 = s.regs 10 ∧
    ∀ i, i < n → t.mem (s.regs 10 + word i) = s.mem (s.regs 11 + word i)

/-- A valid request at the resolved entry admits a finite library return. -/
def Runtime (p : Permissions) (live : Word → Prop) (fn : Word)
    (response : State → Option State) : Prop :=
  ∀ n s, Request p live fn n s → ∃ t, response s = some t ∧ Moved live n s t

/-- The execution includes one response at the resolved entry and
records the exact link, stack, arguments and copied bytes. -/
def Via (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (fn link sp src dst : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace p s call ∧ Request p live fn n call ∧
    call.regs 1 = link ∧ call.regs 2 = sp ∧ call.regs 10 = dst ∧ call.regs 11 = src ∧
    response call = some t ∧ Moved live n call t

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {fn link sp src dst bias : Word} {n : Nat} {s t u : State} {m : Memory} {r : Nat → Word}

/-- A checked prefix contributes no additional library calls. -/
theorem Via.prepend (via : Via p live response fn link sp src dst n t u)
    (path : CheckedTrace p s t) : Via p live response fn link sp src dst n s u := by
  obtain ⟨call, run, rest⟩ := via
  exact ⟨call, path.trans run, rest⟩

/-- From the loaded PLT entry, the single resolved response copies
the exact requested bytes and preserves all live bytes and saved registers. -/
theorem invoke (loaded : Resolved p bias fn m) (runtime : Runtime p live fn response)
    (aligned : (r 2).toNat % 16 = 0) (even : r 1 &&& ~~~1 = r 1)
    (len : r 12 = word n) (bulk : 1 < n) (bound : n ≤ 520)
    (read : Span p.readable (r 11) n) (source : Span live (r 11) n)
    (write : Span p.writable (r 10) n) (free : Span (fun a => ¬live a) (r 10) n) :
    ∃ t, Via p live response fn (r 1) (r 2) (r 11) (r 10) n
          ⟨bias + coreRV64MemmovePLTBase, r, m⟩ t ∧ Moved live n
          ⟨bias + coreRV64MemmovePLTBase, r, m⟩ t := by
  obtain ⟨image, exec, slot, value, bit⟩ := loaded
  obtain ⟨s, run, pc, _, _, same, regs⟩ := arrives (r := r) image slot value bit exec
  have req : Request p live fn n s := by
    simp (disch := decide) only [Request, regs]
    exact ⟨pc, bit, even, aligned, bulk, bound, len, read, source, write, free⟩
  obtain ⟨t, reply, moved⟩ := runtime n s req
  refine ⟨t, ⟨s, run, req, regs _ (by decide) (by decide), regs _ (by decide) (by decide),
    regs _ (by decide) (by decide), regs _ (by decide) (by decide), reply, moved⟩, ?_⟩
  simp (disch := decide) only [Moved, GetOp.Resumes, regs, same] at moved
  obtain ⟨⟨ret, saved, keep⟩, ptr, copied⟩ := moved
  refine ⟨⟨ret, ?_, keep⟩, ptr, copied⟩
  intro j hj
  apply (saved j hj).trans
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact regs j (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Memmove
