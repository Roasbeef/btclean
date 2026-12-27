import BtcLean.Impl.ISA.RV64.LegacyDigest
import BtcLean.Impl.ISA.RV64.MultisigSites

/-!
  # The signature hash call of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The facts of the opcode give the entry condition of the legacy signature
    hash for the script code.
  * The cost of the call does not depend on the steps of the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count)

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp src link : Word}
  {depth cap size : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat} {flags : Script.Flags}
  {script code : List UInt8} {start m : Memory} {recs : List Word}

/-- The addresses of the call of calcSignatureHash. -/
def hashCall (sp : Word) (c : Call) (src : Word) (cap index : Nat) : Legacy.Call :=
  ⟨sp - word 240, c.thread, btcdRV64OpCheckMultiSigBase + 2110, src, cap, c.vm + 8, index⟩

/-- The code of the hash call is part of the linked code. -/
theorem legacy_text {t : Word × Array (BitVec 8)} (mem : t ∈ Legacy.texts) : t ∈ texts :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ mem))

/-- The types of the hash call are part of the linked data. -/
theorem legacy_data {t : Word × Array (BitVec 8)} (mem : t ∈ Legacy.types) : t ∈ datas :=
  List.mem_append_right _ mem

/-- The transaction still has its first bytes. -/
theorem Env.tx_same (env : Env p S V I c cur index flags script start)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m) :
    Spans (Seen p I) m (c.vm + 8) ∧
      Spend.TxRead.body m (c.vm + 8) = Spend.TxRead.body start (c.vm + 8) ∧
      count m (c.vm + 8 + 8) = count start (c.vm + 8 + 8) ∧
      Legacy.callCost H S size m (c.vm + 8) = Legacy.callCost H S size start (c.vm + 8) := by
  have same : ∀ x, Seen p I x → m x = start x := fun x h => f.same x h.2
  have header := env.tx.header.mono fun _ h => h.2
  have ins : count m (c.vm + 8 + 8) = count start (c.vm + 8 + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (f.read (header.field 16 8 (by decide)))
  have outs : count m (c.vm + 8 + 32) = count start (c.vm + 8 + 32) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (f.read (header.field 40 8 (by decide)))
  refine ⟨env.tx.kept same, env.tx.body same, ins, ?_⟩
  rw [Legacy.callCost, Legacy.callCost, Clone.cost, Clone.cost, ins, outs]

/-- The facts of the opcode for the hash call. -/
theorem Env.legacy_site (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m)
    (coded : Scripted p H sp depth recs src cap code m) :
    Legacy.Env p H S (hashCall sp c src cap index) code m ∧
      Legacy.Frame p H S (hashCall sp c src cap index) code.length := by
  have deep := frame.deep.1
  dsimp only at deep
  have g := f.callee (k := 240) (d := S.depth) (top := 296) (by dsimp only; omega)
    (by dsimp only; omega) rfl
  have source := coded.source.callee f.held (k := 240) (d := S.depth) (top := 296)
    (by dsimp only; omega) (by dsimp only; omega)
  have each {x : Word} (h : Seen p I x) :
      Legacy.Input p H S (hashCall sp c src cap index) m x := ⟨h.1, g.off x h.2, g.safe x h.2⟩
  have wide {b : Word} {k : Nat} (h : Span (Seen p I) b k) :
      Span (Legacy.Input p H S (hashCall sp c src cap index) m) b k := h.mono fun _ => each
  have same : ∀ x, Seen p I x → m x = start x := fun x h => f.same x h.2
  have used : (hashCall sp c src cap index).sp = (StackArea.callee ⟨sp, depth, 648⟩ 240 S.depth
      296).sp := rfl
  exact ⟨{
    area := g.used.area
    whole := g.used.whole
    guard := wide (guard_seen g)
    bound := by
      change (readLE m (c.thread + 16) 8).toNat + S.depth ≤ _
      rw [g.read g.guard.2.2]
      exact g.bound
    mark := by
      change H.marks → H.Marked p c.thread (readLE m (c.thread + 16) 8).toNat
      rw [g.read g.guard.2.2]
      exact g.mark
    script := ⟨source.1.1, fun i hi => ⟨source.1.2 i hi, source.2.2.2 i hi, source.2.1.2 i hi⟩⟩
    bytes := coded.bytes
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := Separators.tables_kept same env.slot env.records env.hits env.tables
    barrier := ⟨wide env.barrier.1,
      (g.read (env.barrier.1.mono fun _ h => h.2)).trans env.barrier.2⟩
    types := fun t mem => ⟨wide (constant_seen (env.data t (legacy_data mem))),
      (env.data t (legacy_data mem)).now g⟩
    loaded := fun t mem => linked_now g (env.text t (legacy_text mem))
    image := fun x mem => ⟨each (env.images.1 x mem).1,
      (same x (env.images.1 x mem).1).trans (env.images.1 x mem).2⟩
    tx := Legacy.spans_mono (fun _ => each) (env.tx.kept same)
    lined := Legacy.aligned_after same env.tx env.lined
    sized := env.sized.kept same env.tx }, {
    even := show (btcdRV64OpCheckMultiSigBase + 2110 : Word) &&& ~~~1 =
      btcdRV64OpCheckMultiSigBase + 2110 by decide
    aligned := g.aligned
    deep := ⟨frame.hash, g.held.deep⟩
    write := g.held.write
    read := g.held.read
    records := g.held.records
    guard := g.guard.1
    room := coded.room
    small := coded.small
    code := fun t mem => (env.text t (legacy_text mem)).1 }⟩

end BtcLean.Impl.ISA.RV64.Multisig
