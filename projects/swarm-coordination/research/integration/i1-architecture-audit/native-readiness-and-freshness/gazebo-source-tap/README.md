# Gazebo pose publication through the pinned SubT broker

Run sh replay.sh with Python 3 and g++ supporting C++17. All inputs are pinned;
INPUTS.tsv specifies upstream paths and digests. The adapter extends the
typed test shims from PR 988 and keeps actual selected simulator function
bodies. Generated scene producer frames pass through exact native SubT
ingress, registration and dispatch. It does not run Gazebo, DDS, ROS, physics
or native RF. The Gazebo 4.0.0 release is a pinned compatible-major specimen,
not exact deployment provenance.

Entity type, current bound model ID and authoritative capture-world epoch
are supplied by the fixture. The messages alone need not establish them.
The scalar represents a pose coordinate in the declared fixture, not a
world-frame pose for general nested or linked entities.
