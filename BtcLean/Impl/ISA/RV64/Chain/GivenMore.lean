import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.HeaderGiven
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendBox
import BtcLean.Impl.ISA.RV64.Chain.NewBlock
import BtcLean.Impl.ISA.RV64.Chain.SanityLibs

/-!
  # The assumptions about the block checks with more inputs

  A function that has made an object can use it as an input for the rest of its run. Then the
  assumptions about the other inputs still hold.

  Checked claims:
  * `block_more`: a structure btcutil.Block has the same block.
  * `ContextGiven.more`: the assumptions of checkBlockContext.
  * `SanityLibs.more`: the assumptions of checkBlockSanity.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {C : CoinView} {S S' : Given} {b p x w₁ w₂ : Word}
  {l : List BlockHeader} {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}
  {B : BtcLean.Block} {bs : List Word} {stored : Hash256 → Option BtcLean.Block}

/-- The relation in the form that the lemmas about constants use. -/
theorem extend_of (e : Extends S S') : Model.Extend S S' :=
  fun x own => ⟨e.sub x own, e.same x own⟩

/-- A structure btcutil.Block has the same block. -/
theorem block_more (e : Extends S S') (h : BlockBoxAt G S x B) : BlockBoxAt G S' x B :=
  Model.box_copy h e h.shown (e.within h.own) (e.within h.own') (e.data h.own)
    (e.data (h.own'.part (by region))) (e.slice (h.own'.part (by region)) h.count)
    ((e.read (h.own'.part (by region))).trans h.complete)

/-- A new block with more inputs. -/
theorem NewBlock.more (h : NewBlock G C S stored x bs B) (e : Extends S S') :
    NewBlock G C S' stored x bs B :=
  { h with
    box := block_more e h.box
    boxes := fun i lt => by
      have word : S'.data (x + 72#64) = S.data (x + 72#64) := e.data (h.box.own'.part (by region))
      rw [word, h.boxes i lt, e.data (h.box.txs.at_ lt).2.1] }

/-- The state of a deployment with more inputs. -/
theorem deployment_more {chain node id : Word} {active : Prop}
    (h : Deployment G S chain node id active) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) : Deployment G S' chain node id active where
  state r m ready := h.state r m (ready.forget e guard)

/-- The assumptions of checkBlockContext with more inputs. -/
theorem ContextGiven.more (h : ContextGiven G C S b p l w₁ w₂ good last) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) (null : ¬S'.I 0#64) :
    ContextGiven G C S' b p l w₁ w₂ good last :=
  { h with
    libs := Model.BlockContextLibs.extend h.libs (extend_of e)
    logger := h.logger.imp fun _ => .imp fun _ => .imp fun _ => e.logger
    delay := deployment_more h.delay e guard
    witness := deployment_more h.witness e guard
    null := null
    net := e.network h.net
    versions := by
      rw [e.read h.net.field]
      exact e.versions h.net.params h.versions
    checks := h.checks.more e guard }

/-- The assumptions of checkBlockSanity with more inputs. -/
theorem SanityLibs.more {V : SetView} {times : Nat → Prop} (h : SanityLibs G S V p times)
    (e : Extends S S') : SanityLibs G S' V p times :=
  { h with
    gl := Model.Globals.extend h.gl (extend_of e)
    types := Model.BtcdTypes.extend h.types (extend_of e)
    types' := Model.MerkleTypes.extend h.types' (extend_of e)
    tables := Model.Extend.tables (extend_of e) h.tables
    globals := Model.Extend.globals (extend_of e) h.globals
    opcodes := Model.Extend.opcodes (extend_of e) h.opcodes }

end BtcLean.Impl.ISA.RV64.Chain
