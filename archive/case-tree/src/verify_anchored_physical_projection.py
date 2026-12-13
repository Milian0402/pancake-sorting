#!/usr/bin/env python3
"""Compatibility imports for theorem-neutral anchored projection primitives.

The former module attempted to certify all-size physical semantics from a
bounded projection and has been removed. Active code may import these finite
helpers through this path while migrating to ``anchored_projection_primitives``.
No verifier or theorem-permission report is exported here.
"""
from anchored_projection_primitives import (  # noqa: F401
    ObservationDescriptor,
    Projection,
    canonical_child,
    check_markers,
    declared_targets,
    forget_projection,
    full_index_to_ordinal,
    is_terminal,
    non_gap_tokens,
    observation_descriptors,
    open_policy,
    opposite_port,
    ordinal_containing,
    parse_policy,
    physical_identity_guard,
    predecessor_edge_present,
    remap_projection,
    start_projection,
    token_at_ordinal,
)

__all__ = [
    "ObservationDescriptor",
    "Projection",
    "canonical_child",
    "check_markers",
    "declared_targets",
    "forget_projection",
    "full_index_to_ordinal",
    "is_terminal",
    "non_gap_tokens",
    "observation_descriptors",
    "open_policy",
    "opposite_port",
    "ordinal_containing",
    "parse_policy",
    "physical_identity_guard",
    "predecessor_edge_present",
    "remap_projection",
    "start_projection",
    "token_at_ordinal",
]
