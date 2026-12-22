import RattleMemoryBase

/-!
  # Permitted replies to aligned memory events

  A successful translation may place the bytes at any aligned physical
  address. Loads receive the little-endian value from virtual memory.
  Stores emit all bytes, in address order, and receive an acknowledgment.
  These relations expose Rattle's requests and leave paging and the
  correspondence of physical memory with the virtual bytes to the caller.

  Checked claims:
  * A continuation preserves every request before the old result.
  * An ordinary load or store with a supplied translation uses one event
    for all four or eight bytes.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {α β : Type} {tree next : Prog α} {m : Memory} {a v : Word} {n : Nat}

/-- A read translates the virtual address and requests the contiguous
physical bytes. Every aligned placement and the corresponding reply
from virtual memory reach the same continuation. -/
def ReadsAt (tree : Prog α) (m : Memory) (a : Word) (n : Nat) (next : Prog α) : Prop :=
  ∃ k, tree = .ask (.translate a ⟨.read, .user, .b64⟩) k ∧
    ∀ p : PAddr, p % n = 0 →
      ∃ f, k (.ok p) = .ask (.load (List.range' p n)) f ∧
        f (Bits.zext _ (readLE m a n)) = next

/-- A write translates the virtual address and issues exactly the indicated
bytes at every aligned physical placement. After this request the program
continues with the acknowledgment. -/
def WritesAt (tree : Prog α) (a : Word) (n : Nat) (v : Word) (next : Prog α) : Prop :=
  ∃ k, tree = .ask (.translate a ⟨.write, .user, .b64⟩) k ∧
    ∀ p : PAddr, p % n = 0 →
      k (.ok p) = .ask (.store .plain (Loc.place (List.range' p n) v)) (fun _ => next)

/-- Binding a continuation after a read preserves both requests and
composes the final response with that continuation. -/
theorem ReadsAt.bind (h : ReadsAt tree m a n next) (g : α → Prog β) :
    ReadsAt (tree.bind g) m a n (next.bind g) := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨fun t => (k t).bind g, rfl, ?_⟩
  intro p hp
  obtain ⟨f, load, ret⟩ := hk p hp
  refine ⟨fun t => (f t).bind g, ?_, ?_⟩
  · exact congrArg (fun pr => Prog.bind pr g) load
  · exact congrArg (fun pr => Prog.bind pr g) ret

/-- Binding a continuation after a store preserves the translation,
the store event and the continuation after its acknowledgment. -/
theorem WritesAt.bind (h : WritesAt tree a n v next) (g : α → Prog β) :
    WritesAt (tree.bind g) a n v (next.bind g) := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨fun t => (k t).bind g, rfl, ?_⟩
  intro p hp
  exact congrArg (fun pr => Prog.bind pr g) (hk p hp)

/-- The first event translates the virtual address for a user access.
For any aligned physical reply the program reaches the given continuation. -/
def Translates (tree : Prog α) (kind : AccessKind) (a : Word) (n : Nat)
    (next : PAddr → Prog α) : Prop :=
  ∃ k, tree = .ask (.translate a ⟨kind, .user, .b64⟩) k ∧
    ∀ p : PAddr, p % n = 0 → k (.ok p) = next p

/-- Binding commutes with a successful translation. -/
theorem Translates.bind {kind : AccessKind} {rest : PAddr → Prog α}
    (h : Translates tree kind a n rest) (g : α → Prog β) :
    Translates (tree.bind g) kind a n (fun p => (rest p).bind g) := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨fun t => (k t).bind g, rfl, ?_⟩
  intro p hp
  exact congrArg (fun pr => Prog.bind pr g) (hk p hp)

private theorem within_word {p n : Nat} (width : n = 4 ∨ n = 8) (aligned : p % n = 0) :
    Physical.within 8 p n = true := by
  unfold Physical.within
  change decide (p % 8 + n ≤ 8) = true
  apply decide_eq_true
  rcases width with rfl | rfl <;> omega

private theorem one_piece (cpu : CpuModel) (store : Bool) (p : PAddr) (n : Nat)
    (width : n = 4 ∨ n = 8) (aligned : p % n = 0) :
    Physical.split cpu .ordinary store ⟨0, List.range' p n⟩ =
      .ret [⟨0, List.range' p n⟩] := by
  have head : (List.range' p n).headD 0 = p := by
    rcases width with rfl | rfl <;> rfl
  rw [Physical.split, head, List.length_range', Physical.tears, Physical.tearing,
    within_word width aligned]
  rfl

/-- An aligned four- or eight-byte read issues one load. The returned
bits keep the low part of the answer at the requested width. -/
theorem ordinary_load (cpu : CpuModel) (p : PAddr) (n bits : Nat)
    (width : n = 4 ∨ n = 8) (aligned : p % n = 0) :
    Physical.load cpu .ordinary bits (List.range' p n) =
      .ask (.load (List.range' p n)) (fun value => .ret (Bits.zext bits value)) := by
  rw [Physical.load, one_piece cpu false p n width aligned]
  change Prog.ask (.load (List.range' p n))
    (fun x => .ret ((0 : BitVec bits) ||| (Bits.zext bits x <<< (0 : Nat)))) = _
  simp

/-- An aligned four- or eight-byte write from a 64-bit register requests
one plain store of its low bytes and then returns. -/
theorem ordinary_store (cpu : CpuModel) (p : PAddr) (n : Nat) (v : Word)
    (width : n = 4 ∨ n = 8) (aligned : p % n = 0) :
    Physical.store cpu .ordinary .plain (List.range' p n) v =
      .ask (.store .plain (Loc.place (List.range' p n) v)) (fun _ => .ret ()) := by
  rw [Physical.store, one_piece cpu true p n width aligned]
  change Prog.ask (.store .plain (Loc.place (List.range' p n) (v >>> (0 : Nat))))
    (fun _ => .ret ()) = _
  simp

/-- A location returned by an aligned read translation supplies all
its bytes to a single load in the same register state. -/
theorem Translates.load {pre : Prog (Loc × Regs)} {r : Regs}
    (h : Translates pre .read a n (fun p => .ret (List.range' p n, r)))
    (e : Sem.Env) (m : Memory) (bits : Nat) (width : n = 4 ∨ n = 8)
    (size : bits = 8 * n) :
    ReadsAt (pre.bind fun x => Sem.load bits x.1 e x.2) m a n
      (.ret (Bits.zext bits (readLE m a n), r)) := by
  obtain ⟨k, event, ok⟩ := h.bind (fun x => Sem.load bits x.1 e x.2)
  refine ⟨k, event, ?_⟩
  intro p hp
  rw [ok p hp]
  change ∃ f, (Physical.load e.cpu .ordinary bits (List.range' p n)).bind
    (fun v => .ret (v, r)) = Prog.ask (.load (List.range' p n)) f ∧ _
  rw [ordinary_load e.cpu p n bits width hp]
  refine ⟨fun v => .ret (Bits.zext bits v, r), rfl, ?_⟩
  change Prog.ret (Bits.zext bits (Bits.zext (8 * (List.range' p n).length) (readLE m a n)), r) = _
  rw [List.length_range', ← size, Bits.zext, BitVec.setWidth_eq]

/-- A location returned by an aligned write translation receives all
its bytes from one ordinary store in the same register state. -/
theorem Translates.store {pre : Prog (Loc × Regs)} {r : Regs}
    (h : Translates pre .write a n (fun p => .ret (List.range' p n, r)))
    (e : Sem.Env) (v : Word) (width : n = 4 ∨ n = 8) :
    WritesAt (pre.bind fun x => Sem.store x.1 v e x.2) a n v (.ret ((), r)) := by
  obtain ⟨k, event, ok⟩ := h.bind (fun x => Sem.store x.1 v e x.2)
  refine ⟨k, event, ?_⟩
  intro p hp
  rw [ok p hp]
  change (Physical.store e.cpu .ordinary .plain (List.range' p n) v).bind
    (fun x => .ret (x, r)) = _
  rw [ordinary_store e.cpu p n v width hp]
  rfl

#assert_axioms ReadsAt.bind
#assert_axioms WritesAt.bind
#assert_axioms Translates.load
#assert_axioms Translates.store

end BtcLean.Impl.ISA.X86.Rattle
