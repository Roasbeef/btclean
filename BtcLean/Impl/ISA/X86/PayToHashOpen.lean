import BtcLean.Impl.ISA.X86.PayToHashSpend

/-!
  # From Execute's entry to the first opcode on x86-64

  Checked claims:
  * Execute and the loop reach Step with the engine and an empty main stack in
    place.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

set_option maxRecDepth 32768

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (payToScriptHashScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.PayToHash.Tail (layout)

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {k : Site} {c : Cursor} {t : State}
  {v : View} {m : Memory}

/-- The caller called Execute on the engine of this site. -/
def Called (k : Site) (t : State) : Prop :=
  t.pc = btcdAMD64ExecuteBase ∧ t.regs 4 = k.old + 200 ∧ t.regs 5 = k.bp ∧ t.regs 0 = k.vm ∧
    t.regs 14 = k.g ∧ t.fsBase = k.fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
    readLE t.mem (k.old + 200) 8 = k.ra

/-- The words of the frames at the first opcode. -/
theorem opened_saved {sp vm bp ra : Word} (link : readLE m (sp + 432) 8 = ra) :
    SavedCalls (stepStores (saved m sp vm bp) sp vm) sp vm bp ra := by
  simp (disch := decide) only [SavedCalls, stepStores, saved, Execute.wrapper,
    DisjointRead.read_field, Scan.read_eight, link]
  trivial

/-- Execute reaches Step at the first opcode of the first script. -/
theorem open_run (w : World p H I t.mem k.old k.g k.vm k.pair k.main k.depth)
    (script : ParseInput p (Around I k.old) t.mem k.old k.g c.data c.cap c.bytes)
    (e : Engine p H ⟨base k.old, k.depth, layout.top⟩ J t.mem k.vm k.main (v.fields k.main))
    (callback : readLE t.mem (k.vm + 432) 8 = 0) (new : Fresh v c) (entry : Called k t) :
    CheckedArrives p t fun u => Ready p H I k c u ∧ Since p H I k 0 1003 t.mem u.mem := by
  have env := w.wide script
  have access := env.access (script_wide (H := H) script)
  obtain ⟨pc, rs, flags, m, fs⟩ := t
  obtain ⟨addr, sp, bp, ptr, thread, seg, lo, hi, link⟩ := entry
  dsimp only at addr sp bp ptr thread seg lo hi link callback e w script env access ⊢
  subst addr seg
  have top : k.old + 200 = child k.old + 432 := by simp only [child]; bv_omega
  rw [top] at sp link
  have safe := separate (env.free _ _ env.images.wrapper.2.2.1 env.images.wrapper.2.2.2)
  have loopSafe := separate (env.free _ _ env.images.loop.2.2.1 env.images.loop.2.2.2)
  have version : readLE m (k.vm + 80) 2 = 0 := e.fields (80, 2, 0) (by simp)
  have room : (readLE m (rs 14 + 16) 8).toNat < (child k.old).toNat := by
    rw [thread]
    exact env.parser.room
  have space := access.read.1
  have high (x : Word) (le : x.toNat ≤ 432) :
      (child k.old).toNat ≤ (child k.old + x).toNat := by
    rw [BitVec.toNat_add]
    omega
  refine arrives_bind (Execute.enter env.images.wrapper.1 env.images.wrapper.2.1 safe access.write
    access.engine access.apart version callback sp ptr (thread ▸ access.guard)
    (room.trans_le (high 432 (by decide))))
    fun u ⟨pc1, sp1, bp1, ptr1, g1, fs1, lo1, hi1, mem1⟩ => ?_
  obtain ⟨_, rs1, flags1, _, _⟩ := u
  dsimp only at pc1 sp1 bp1 ptr1 g1 fs1 lo1 hi1 mem1
  subst pc1 fs1 mem1
  have framed : Framed m (Execute.wrapper m (child k.old) (rs 5)) (child k.old) 440 := by
    unfold Execute.wrapper
    exact Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl)
  refine arrives_mono (Execute.firstStep (framed.mapped loopSafe env.images.loop.1)
    env.images.loop.2.1 loopSafe access.write (by rw [g1, thread]; exact access.guard)
    (by rw [g1, thread]; exact access.outside) (by
      rw [g1]
      exact room.trans_le (high 408 (by decide)))
    sp1 bp1 ptr1 (lo1.trans lo) (hi1.trans hi))
    fun u ⟨pc, top, frame, ptr, g, fs, lo, hi, mem⟩ => ?_
  exact start_ready w script e new ⟨pc, top, frame, ptr, g.trans (g1.trans thread), fs, lo, hi⟩
    (by rw [mem, bp]; exact opened_saved link) (by rw [mem]; exact Execute.saved_framed _ _ _ _)

/-- The first script of a spend. -/
abbrev unlock (data cap : Word) (bytes : List UInt8) : Cursor := ⟨data, cap, 0, bytes, 0, 0, 0, 0⟩

/-- A spend of a P2SH output at the entry of Execute. The loop is at `k`, and the
view `v` lists the fields of the engine. Each library call has `d` bytes of
stack, and one Hash160 takes `fee` from the heap. -/
structure Opened (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (k : Site) (v : View) (d fee : Nat) (sdata scap data cap : Word)
    (bytes digest : List UInt8) : Prop where
  /-- The premises of the loop. -/
  world : World p H I m k.old k.g k.vm k.pair k.main k.depth
  /-- The code, the library and the caller. -/
  runtime : Runtime p lib H I m k d fee
  /-- The fields of the engine. -/
  fields : Holds m k.vm (v.fields k.main)
  /-- There is no debug callback. -/
  callback : readLE m (k.vm + 432) 8 = 0
  /-- The tokenizer is at the start of the unlocking script, and the main stack is
  empty. -/
  fresh : Fresh v (unlock sdata scap bytes)
  /-- The list of the scripts has room for two of them. -/
  limit : v.limit = word 2
  /-- CLEANSTACK is off. -/
  clean : v.flags.getLsbD 5 = false
  /-- There is no saved stack. -/
  saved : v.saved.2 = (0, 0)
  /-- The unlocking script. -/
  unlocking : ParseInput p (Around I k.old) m k.old k.g sdata scap bytes
  /-- The locking script. -/
  locking : ParseInput p (Around I k.old) m k.old k.g data cap (payToScriptHashScript digest)
  /-- Both scripts are inputs. -/
  texts : Span I sdata bytes.length ∧ Span I data (payToScriptHashScript digest).length
  /-- The hash has 20 bytes. -/
  size : digest.length = 20
  /-- The unlocking script is within the size limit. -/
  short : bytes.length ≤ 10000
  /-- The list of the scripts is an input. -/
  list : Span p.readable v.list 48 ∧ Span I v.list 48
  /-- Its second entry is the locking script. -/
  second : RV64.NewEngine.SliceAt m (v.list + word (24 * 1)) data
    (word (payToScriptHashScript digest).length) cap

/-- The loop starts with an empty stack. -/
theorem Opened.run {lib : Library} {d fee : Nat} {sdata scap data cap : Word}
    {bytes digest : List UInt8} (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (entry : Called k t) (mem : t.mem = m) :
    CheckedArrives p t (Here p H I m k (unlock sdata scap bytes) [] [] v 0) := by
  subst mem
  have none (P : Word → Prop) (a : Word) : Span P a (24 * ([] : List (List UInt8)).length) :=
    ⟨by have := a.isLt; simp; omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  refine arrives_mono (open_run h.world h.unlocking
    (.of_whole h.world.engine h.world.items h.world.apart h.fields (by simp)) h.callback h.fresh
    entry)
    fun u ⟨ready, since⟩ => ⟨I, ready, ?_⟩
  have start : Stands p H I t.mem k (unlock sdata scap bytes) [] [] v 0 I t.mem :=
    { on := ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      fixed := fun q mem => h.fields q (fixed_sub v h.fresh.2.2.2.2.2.1 h.fresh.2.2.2.2.2.2.2 q mem)
      copy := ⟨none _ _, none _ _⟩
      kept := fun i hi => absurd hi (Nat.not_lt_zero i)
      moved := .refl
      text := h.texts.1
      place := fun bad => absurd bad (show (0 : Word) ≠ 2 by decide) }
  exact start.along (ys := []) ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ since.trail
    ⟨rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.PayToHash
