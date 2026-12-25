import BtcLean.Impl.ISA.X86.OpCheckSigAnswer
import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashHash
import BtcLean.Impl.ISA.X86.PayToHashImage
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # btcd's HASH160 opcode on x86-64

  Checked claims:
  * Every run with at least one item replaces the top item by a new array that
    holds its HASH160, and returns nil.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items written)

set_option maxRecDepth 32768

/-- The slice header at `slot` is the new item `data`. -/
def Added (p : Permissions) (H : GoHeap) (data : List UInt8) (slot : Word) (m heap : Memory) :
    Prop :=
  ∃ o, SliceAt heap slot o (word data.length) (word data.length) ∧ New p H o data.length m heap ∧
    Stored o data heap

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm ptr room : Word}
  {depth d fee n cap : Nat} {I : Word → Prop} {start : Memory} {s : State} {bytes : List UInt8}

/-- The digest has 20 bytes. -/
theorem Digest.stored {o : Word} {m : Memory} (h : Digest o bytes m) :
    Stored o (BtcLean.Hash160.hash160 bytes) m := fun i hi => by
  have small : i < 20 := BtcLean.Hash160.hash160_length bytes ▸ hi
  rw [h i small, List.getD_eq_getElem _ _ hi]

/-- Every run of opcodeHash160 replaces the top item by its HASH160. -/
theorem hash160_run
    (enter : GoEnter p H depth 48 btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 248 + d ≤ depth)
    (at_ : s.regs 6 = vm) (engine : Span p.readable vm 1)
    (items : Items p H ⟨s.regs 4, depth, 48⟩ I s.mem vm main n cap)
    (size : readLE s.mem (vm + 296) 8 = word (n + 1))
    (item : ItemAt p H ⟨s.regs 4, depth, 48⟩ vm s.mem (main + word (24 * n)) ptr room bytes)
    (heap : H.charge 20 + fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      readLE t.mem (vm + 296) 8 = word (n + 1) ∧
      Added p H (BtcLean.Hash160.hash160 bytes) (main + word (24 * n)) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) (written vm main n ++ [(s.regs 4 + 8, 40)])
        (H.charge 20 + fee) s.mem t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160) ∈ texts by
    simp [texts])
  have nip := image.code _ (show (btcdAMD64NipNBase, btcdAMD64NipN) ∈ texts by simp [texts])
  have make := image.code _ (show (btcdAMD64NewObjectBase, btcdAMD64NewObject) ∈ texts by
    simp [texts])
  have hash := image.code _ (show (btcdAMD64Hash160Base, btcdAMD64Hash160) ∈ texts by simp [texts])
  have type := image.data _ (show (GoType.twenty.base, GoType.twenty.image) ∈ tables by
    simp [tables])
  have small := items.small
  have more := items.room
  have held := enter.frame.held
  have top : Hash.layout.top ≤ 104 + 48 := by decide
  have fits : 104 + (144 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Hash.layout) (d := 144 + d)
    (rs := written vm main n) enter fits (by decide)
  have items : Items p H ⟨sp, 144 + d, Hash.layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 104) enter.frame fits top
  have item : ItemAt p H ⟨sp, 144 + d, Hash.layout.top⟩ vm s.mem (main + word (24 * n)) ptr
      room bytes := by
    subst down
    exact item.callee (k := 104) held fits top
  have mine : (vm + 296, 8) ∈ written vm main n ∧
      (main + word (24 * n), 24) ∈ written vm main n := ⟨.head _, .tail _ (.head _)⟩
  have some' : 8 ≤ 144 + d := by omega
  refine .block (Hash.enter b.kept code user some' run at_ (user.read engine))
    fun t ⟨m, k, at1, t0, t3⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  refine .block (pop_item b mine.1 at1 (by decide) nip user (by omega) (by decide) t0 t3 items1
    (j := n) (by omega) (size1.trans size) (item.kept k) (of_decide_eq_true rfl))
    fun t ⟨⟨run, u0, u3, u1, u7⟩, b, items, count, still⟩ => ?_
  have item := still _ _ _ _ (item.kept k)
  have left := b.effect.grown.room
  refine .block (Hash.save b.kept code user some' run u0 u3 u1 u7) fun u ⟨m1, k1, at2, v0⟩ => ?_
  refine k1.make calls.makes at2 make (by omega) (by decide) type v0
    (by change 0 + H.charge 20 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun v run k2 own fresh => ?_
  refine .block (Hash.ask k2.rebase code user some' run rfl)
    fun w ⟨m2, k3, at3, w0, w3, w1⟩ => ?_
  have item := (item.kept k2).kept k3
  have grown : H.room t.mem ≤ H.room v.mem + (0 + H.charge 20) := k2.effect.grown.room
  refine hash_call calls.hashes k3 at3 hash (by omega) (by decide) w0 w3 w1 item.fits item.source
    item.stored (by omega) (of_decide_eq_true rfl) (by decide)
    fun v' run k4 digest => ?_
  have k5 := k2.join k4
  refine .block (Hash.copy k5 code user run digest (own.after k4.effect.grown) fresh.free)
    fun w' ⟨run, k6, digest, own', x1⟩ => ?_
  have c := b.turn k6
  obtain ⟨items', count'⟩ := items.kept k6
  refine .block (Hash.append c.rebase code user enter.canonical image.opcodes run x1 items'
    (count'.trans count) mine) fun x ⟨run, x0, x3, e, count, slot⟩ => ?_
  have total := (c.join e).weaken (more := H.charge 20 + fee)
    (by change 0 + (0 + H.charge 20 + (0 + fee)) + 0 ≤ _; omega)
  have ⟨back, effect⟩ := close total run
  have width := BtcLean.Hash160.hash160_length bytes
  have new := New.of_owned own' fresh.free
  refine .done ⟨back, x0, x3, count, ⟨v.regs 0, by rw [width]; exact slot,
    by rw [width]; exact (new.before b.effect.grown).after e.effect.grown, fun i hi => ?_⟩,
    effect⟩
  have small : i < 20 := width ▸ hi
  refine (e.effect.kept _ (own'.safe.2 i small) fun r mem => ?_).trans (digest.stored i hi)
  rcases List.mem_append.mp mem with mem | mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (items.count.miss fresh.free).flip i small
    exact (items.slot.miss fresh.free).flip i small
  exact c.kept.clear (.owned own') r mem i small

end BtcLean.Impl.ISA.X86.PayToHash
