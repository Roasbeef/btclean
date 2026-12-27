import BtcLean.Impl.ISA.RV64.Chain.Model.Take
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # A simple Go program on x86-64 that meets the assumptions about the runtime

  The proofs about btcd assume contracts for the runtime and for libraries.
  Contracts that contradict each other would make these proofs empty. This
  directory builds one program that meets the contracts on x86-64.

  The memory, the heap and the permissions are those of the
  [simple program for RV64](../../../RV64/Chain/Model/Arena.lean). A program on
  this machine only uses canonical addresses. Each function of the library is a
  Lean function from states to states. It returns to the address on the stack.

  Checked claims:
  * `Low.owned`, `Low.shown` and `Low.fresh`: what the RV64 program may do with a
    range of canonical addresses, this program may do too.
  * `take_low`: a new object has canonical addresses.
  * `leads_wide` and `leads_back`: a call of the library leads to its conclusion if the step of the
    memory is one of the library and the result has the stated properties.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (access heap Grows next take used)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Able)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The program whose library function at each address is given by `serve`. -/
def program (serve : Word → State → State) : Program where
  p := access
  lib := ⟨fun s => Frozen (user access) s.mem (serve s.pc s).mem, fun s t => t = serve s.pc s⟩
  heap := heap
  thread := 0x0f000000#64
  top := 0x30000000
  deep := 0x1000
  fee := 0x10000
  tidy _ := True
  tidy_view _ _ _ h := h
  keep _ _ ready reply := reply ▸ ready
  top_le := by decide
  stack x floor _ := ⟨trivial, by
    change 0x20000000 ≤ x.toNat at floor
    change 0x0f001000 ≤ x.toNat
    omega⟩
  records_off x mine := by
    have mine : (x - RV64.Chain.Model.counter).toNat < 8 := mine
    change x.toNat < 0x20000000 ∨ _
    left
    bv_omega

/-- All addresses of the range are canonical. -/
def Low (r : Word × Nat) : Prop := ∀ x, Hits r x → Canonical x

/-- A return to the address on the stack with the registers `q` and the memory
`m`. -/
def back (s : State) (q : Nat → Word) (m : Memory) : State :=
  ⟨readLE s.mem (s.regs 4) 8, fun k => if k = 4 then s.regs 4 + 8#64 else q k, s.flags, m,
    s.fsBase⟩

variable {serve : Word → State → State} {other : Word → Btcd.RiscV.State → Btcd.RiscV.State}
  {pc fs : Word} {r q : Nat → Word} {f : Flags} {m out : Memory} {al n depth cost : Nat}
  {s : Word × Nat} {rs ws l old : List (Word × Nat)} {S : Given} {g : State → State}
  {result : (Nat → Word) → Memory → Prop} {byte : Nat → BitVec 8}

/-- The program may read the range. -/
theorem Low.shown (low : Low s) (h : Shown access.readable al s) : Shown (reads access) al s :=
  ⟨h.aligned, h.read.1, fun _ lt => ⟨low _ (hits_offset lt), trivial⟩⟩

/-- The program may write the range. -/
theorem Low.owned (low : Low s) (h : Owned access.readable access.writable al s) :
    Owned (reads access) (writes access) al s :=
  ⟨low.shown h.toShown, h.write.1, fun i lt => ⟨low _ (hits_offset lt), h.write.2 i lt⟩⟩

/-- The range is new. -/
theorem Low.fresh (low : Low s) (h : Fresh (RV64.Chain.Model.program other) m out old s) :
    Fresh (program serve).base m out old s := fun x hit =>
  ⟨⟨low x hit, (h x hit).1⟩, (h x hit).2⟩

/-- A range that the program may write has canonical addresses. -/
theorem low_of (h : Able (program serve).base S s) : Low s := fun x hit => (h x hit).1.1

/-- A range that ends at a small address has canonical addresses. -/
theorem low_small (small : s.1.toNat + s.2 ≤ 2 ^ 47) : Low s := fun x hit => by
  have hit : (x - s.1).toNat < s.2 := hit
  change x.toNat < 2 ^ 47
  bv_omega

/-- A new object has canonical addresses. -/
theorem take_low (room : 8 * ((n + 7) / 8) ≤ heap.room m) : Low (next m, n) := fun x hit => by
  have at_ := RV64.Chain.Model.next_hits hit room
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have := RV64.Chain.Model.used_le m
  change x.toNat < 2 ^ 47
  omega

/-- A new object is new for this program. -/
theorem take_fresh (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    Fresh (program serve).base m (take m n byte) old (next m, n) :=
  (take_low room).fresh (RV64.Chain.Model.take_fresh (serve := fun _ t => t) room)

/-- The program may read and write a new object. -/
theorem take_owned (al : Nat) (dvd : 8 % al = 0) (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    Owned (reads access) (writes access) al (next m, n) :=
  (take_low room).owned (RV64.Chain.Model.take_owned al dvd room)

/-- Writes to the ranges of the call are a step of the library. -/
theorem grows_stores {sp : Word} {w : List (Word × Nat)} (writes : Changes w m out)
    (able : ∀ r ∈ w, Able (program serve).base S r) (sub : ∀ r ∈ w, r ∈ rs) :
    Grows sp rs 0 m out :=
  .writes writes (fun r mem x hit => ⟨(able r mem x hit).1.2, (able r mem x hit).2.1⟩)
    fun r mem _ hit _ off => outside_iff.mp off r (sub r mem) hit

/-- A step of the library writes canonical addresses only. -/
theorem grows_frozen (high : (r 4).toNat + 8 ≤ 0x30000000) (narrow : ∀ s ∈ rs, Low s)
    (grows : Grows (r 4) rs cost m out) : Frozen (user access) m out := by
  intro x fixed
  by_cases low : Canonical x
  · exact grows.frozen x fun own => fixed ⟨low, own⟩
  · have far : 2 ^ 47 ≤ x.toNat := Nat.le_of_not_lt low
    refine grows.kept x ⟨⟨.inr (by omega), fun other => ?_⟩, fun mine => ?_, .inr (by omega)⟩
      (outside_iff.mpr fun s mem hit => low (narrow s mem x hit))
    · have other : (x - RV64.Chain.Model.buffer).toNat < 64 := other
      bv_omega
    · have mine : (x - RV64.Chain.Model.counter).toNat < 8 := mine
      bv_omega

/-- A call of a function that returns to the address on the stack. It keeps the
registers of the Go convention, and its effect on the memory is a step of the
library. The ranges `ws` that it may write have canonical addresses. -/
theorem leads_wide (at_ : serve pc = g)
    (eq : g ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩ q out)
    (ready : Ready (program serve) S r m rs l depth cost) (narrow : ∀ s ∈ ws, Low s)
    (grows : Grows (r 4) ws cost m out)
    (same : q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧ q 48 = r 48)
    (ok : result (fun k => if k = 4 then r 4 + 8#64 else q k) out) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ ws cost result) := by
  have goes : serve pc ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩ q out := by rw [at_, eq]
  refine .call (show Frozen (user access) m (serve pc ⟨pc, r, f, m, fs⟩).mem from
    goes ▸ grows_frozen ready.high narrow grows) ⟨_, rfl⟩ fun t reply => .done ?_
  obtain rfl : t = back ⟨pc, r, f, m, fs⟩ q out := reply.trans goes
  exact {
    at_ := rfl
    top := rfl
    same := fun k mem => by
      simp only [savedGo, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      exacts [same.1, same.2.1, same.2.2.1, same.2.2.2.1]
    forward := (congrArg (fun w : Word => w.getLsbD 0) same.2.2.2.2).trans ready.forward
    tls := rfl
    live := grows.live
    room := grows.room
    tidy := trivial
    kept := grows.kept
    out := ok }

/-- The same if the ranges are those of the precondition. -/
theorem leads_back (at_ : serve pc = g)
    (eq : g ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩ q out)
    (ready : Ready (program serve) S r m rs l depth cost) (grows : Grows (r 4) rs cost m out)
    (same : q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧ q 48 = r 48)
    (ok : result (fun k => if k = 4 then r 4 + 8#64 else q k) out) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ rs cost result) :=
  leads_wide at_ eq ready (fun s mem => low_of (ready.able s mem)) grows same ok

end BtcLean.Impl.ISA.X86.Chain.Model
